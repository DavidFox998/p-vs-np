/-!
# The Tapestry — NT 02-Mk, part 2 of 2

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


/-- Mark 10:31 (Pym 46, 6138). -/
def v1_0 : VerseOf .Greek := [
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omicron, .Iota],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Iota]
  ]
theorem v1_0_pair : verseCount .Greek v1_0 = 46 ∧ verseTotal .Greek v1_0 = 6138 := ⟨rfl, rfl⟩

/-- Mark 10:32 (Pym 171, 18857). -/
def v1_1 : VerseOf .Greek := [
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Delta, .Omega],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Pi, .Rho, .Omicron, .Alpha, .Gamma, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Alpha, .Mu, .Beta, .Omicron, .Upsilon, .Nu, .Tau, .Omicron],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Phi, .Omicron, .Beta, .Omicron, .Upsilon, .Nu, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Sigma, .Upsilon, .Mu, .Beta, .Alpha, .Iota, .Nu, .Epsilon, .Iota, .Nu]
  ]
theorem v1_1_pair : verseCount .Greek v1_1 = 171 ∧ verseTotal .Greek v1_1 = 18857 := ⟨rfl, rfl⟩

/-- Mark 10:33 (Pym 155, 16879). -/
def v1_2 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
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
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omega, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota, .Nu]
  ]
theorem v1_2_pair : verseCount .Greek v1_2 = 155 ∧ verseTotal .Greek v1_2 = 16879 := ⟨rfl, rfl⟩

/-- Mark 10:34 (Pym 101, 12590). -/
def v1_3 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Pi, .Alpha, .Iota, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Pi, .Tau, .Upsilon, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Sigma, .Tau, .Iota, .Gamma, .Omega, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_3_pair : verseCount .Greek v1_3 = 101 ∧ verseTotal .Greek v1_3 = 12590 := ⟨rfl, rfl⟩

/-- Mark 10:35 (Pym 110, 11533). -/
def v1_4 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Omicron, .Iota],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Zeta, .Epsilon, .Beta, .Epsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon],
    [.Theta, .Epsilon, .Lambda, .Omicron, .Mu, .Epsilon, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Omicron],
    [.Epsilon, .Alpha, .Nu],
    [.Alpha, .Iota, .Tau, .Eta, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Sigma, .Epsilon],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Iota, .Nu]
  ]
theorem v1_4_pair : verseCount .Greek v1_4 = 110 ∧ verseTotal .Greek v1_4 = 11533 := ⟨rfl, rfl⟩

/-- Mark 10:36 (Pym 32, 3542). -/
def v1_5 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Iota],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Tau, .Epsilon],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v1_5_pair : verseCount .Greek v1_5 = 32 ∧ verseTotal .Greek v1_5 = 3542 := ⟨rfl, rfl⟩

/-- Mark 10:37 (Pym 74, 8205). -/
def v1_6 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Kappa],
    [.Delta, .Epsilon, .Xi, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Alpha, .Rho, .Iota, .Sigma, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Delta, .Omicron, .Xi, .Eta],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v1_6_pair : verseCount .Greek v1_6 = 74 ∧ verseTotal .Greek v1_6 = 8205 := ⟨rfl, rfl⟩

/-- Mark 10:38 (Pym 105, 10610). -/
def v1_7 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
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
    [.Pi, .Iota, .Nu, .Omega],
    [.Eta],
    [.Tau, .Omicron],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Mu, .Alpha],
    [.Omicron],
    [.Epsilon, .Gamma, .Omega],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Zeta, .Omicron, .Mu, .Alpha, .Iota],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v1_7_pair : verseCount .Greek v1_7 = 105 ∧ verseTotal .Greek v1_7 = 10610 := ⟨rfl, rfl⟩

/-- Mark 10:39 (Pym 105, 10992). -/
def v1_8 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Theta, .Alpha],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Omicron, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Omicron],
    [.Epsilon, .Gamma, .Omega],
    [.Pi, .Iota, .Nu, .Omega],
    [.Pi, .Iota, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Mu, .Alpha],
    [.Omicron],
    [.Epsilon, .Gamma, .Omega],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Zeta, .Omicron, .Mu, .Alpha, .Iota],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon]
  ]
theorem v1_8_pair : verseCount .Greek v1_8 = 105 ∧ verseTotal .Greek v1_8 = 10992 := ⟨rfl, rfl⟩

/-- Mark 10:40 (Pym 67, 7748). -/
def v1_9 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Delta, .Epsilon, .Xi, .Iota, .Omega, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Eta],
    [.Epsilon, .Xi],
    [.Epsilon, .Upsilon, .Omega, .Nu, .Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Mu, .Omicron, .Nu],
    [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Iota, .SigmaFinal],
    [.Eta, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Tau, .Alpha, .Iota]
  ]
theorem v1_9_pair : verseCount .Greek v1_9 = 67 ∧ verseTotal .Greek v1_9 = 7748 := ⟨rfl, rfl⟩

/-- Mark 10:41 (Pym 57, 5328). -/
def v1_10 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Delta, .Epsilon, .Kappa, .Alpha],
    [.Eta, .Rho, .Xi, .Alpha, .Nu, .Tau, .Omicron],
    [.Alpha, .Gamma, .Alpha, .Nu, .Alpha, .Kappa, .Tau, .Epsilon, .Iota, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon]
  ]
theorem v1_10_pair : verseCount .Greek v1_10 = 57 ∧ verseTotal .Greek v1_10 = 5328 := ⟨rfl, rfl⟩

/-- Mark 10:42 (Pym 134, 17979). -/
def v1_11 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Iota],
    [.Delta, .Omicron, .Kappa, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Epsilon, .Iota, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Upsilon, .Rho, .Iota, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Zeta, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_11_pair : verseCount .Greek v1_11 = 134 ∧ verseTotal .Greek v1_11 = 17979 := ⟨rfl, rfl⟩

/-- Mark 10:43 (Pym 68, 7721). -/
def v1_12 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Chi],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Nu],
    [.Theta, .Epsilon, .Lambda, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v1_12_pair : verseCount .Greek v1_12 = 68 ∧ verseTotal .Greek v1_12 = 7721 := ⟨rfl, rfl⟩

/-- Mark 10:44 (Pym 45, 5156). -/
def v1_13 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Nu],
    [.Theta, .Epsilon, .Lambda, .Eta],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal]
  ]
theorem v1_13_pair : verseCount .Greek v1_13 = 45 ∧ verseTotal .Greek v1_13 = 5156 := ⟨rfl, rfl⟩

/-- Mark 10:45 (Pym 94, 10658). -/
def v1_14 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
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
theorem v1_14_pair : verseCount .Greek v1_14 = 94 ∧ verseTotal .Greek v1_14 = 10658 := ⟨rfl, rfl⟩

/-- Mark 10:46 (Pym 137, 18343). -/
def v1_15 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Iota, .Chi, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron],
    [.Iota, .Epsilon, .Rho, .Iota, .Chi, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon],
    [.Iota, .Kappa, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .Mu, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Rho, .Tau, .Iota, .Mu, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Alpha, .Iota, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Eta, .Tau, .Omicron],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu]
  ]
theorem v1_15_pair : verseCount .Greek v1_15 = 137 ∧ verseTotal .Greek v1_15 = 18343 := ⟨rfl, rfl⟩

/-- Mark 10:47 (Pym 78, 6114). -/
def v1_16 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Nu, .Alpha, .Zeta, .Alpha, .Rho, .Eta, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Kappa, .Rho, .Alpha, .Zeta, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Upsilon, .Iota, .Epsilon],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Sigma, .Omicron, .Nu],
    [.Mu, .Epsilon]
  ]
theorem v1_16_pair : verseCount .Greek v1_16 = 78 ∧ verseTotal .Greek v1_16 = 6114 := ⟨rfl, rfl⟩

/-- Mark 10:48 (Pym 69, 7224). -/
def v1_17 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Iota, .Mu, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Sigma, .Iota, .Omega, .Pi, .Eta, .Sigma, .Eta],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Zeta, .Epsilon, .Nu],
    [.Upsilon, .Iota, .Epsilon],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Sigma, .Omicron, .Nu],
    [.Mu, .Epsilon]
  ]
theorem v1_17_pair : verseCount .Greek v1_17 = 69 ∧ verseTotal .Greek v1_17 = 7224 := ⟨rfl, rfl⟩

/-- Mark 10:49 (Pym 82, 12543). -/
def v1_18 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Phi, .Omega, .Nu, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omega, .Nu, .Omicron, .Upsilon, .Sigma, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Theta, .Alpha, .Rho, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon],
    [.Phi, .Omega, .Nu, .Epsilon, .Iota],
    [.Sigma, .Epsilon]
  ]
theorem v1_18_pair : verseCount .Greek v1_18 = 82 ∧ verseTotal .Greek v1_18 = 12543 := ⟨rfl, rfl⟩

/-- Mark 10:50 (Pym 53, 5398). -/
def v1_19 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Beta, .Alpha, .Lambda, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Alpha, .Pi, .Eta, .Delta, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu]
  ]
theorem v1_19_pair : verseCount .Greek v1_19 = 53 ∧ verseTotal .Greek v1_19 = 5398 := ⟨rfl, rfl⟩

/-- Mark 10:51 (Pym 83, 10677). -/
def v1_20 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Rho, .Alpha, .Beta, .Beta, .Omicron, .Upsilon, .Nu, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Nu, .Alpha, .Beta, .Lambda, .Epsilon, .Psi, .Omega]
  ]
theorem v1_20_pair : verseCount .Greek v1_20 = 83 ∧ verseTotal .Greek v1_20 = 10677 := ⟨rfl, rfl⟩

/-- Mark 10:52 (Pym 83, 11376). -/
def v1_21 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon],
    [.Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Sigma, .Epsilon, .Sigma, .Omega, .Kappa, .Epsilon, .Nu],
    [.Sigma, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Beta, .Lambda, .Epsilon, .Psi, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Delta, .Omega]
  ]
theorem v1_21_pair : verseCount .Greek v1_21 = 83 ∧ verseTotal .Greek v1_21 = 11376 := ⟨rfl, rfl⟩

/-- Mark 11:1 (Pym 97, 11253). -/
def v1_22 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Gamma, .Gamma, .Iota, .Zeta, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Beta, .Eta, .Theta, .Phi, .Alpha, .Gamma, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Eta, .Theta, .Alpha, .Nu, .Iota, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Iota, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Delta, .Upsilon, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_22_pair : verseCount .Greek v1_22 = 97 ∧ verseTotal .Greek v1_22 = 11253 := ⟨rfl, rfl⟩

/-- Mark 11:2 (Pym 150, 18712). -/
def v1_23 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Omega, .Mu, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Nu, .Alpha, .Nu, .Tau, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Epsilon, .Upsilon, .Rho, .Eta, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Pi, .Omega, .Lambda, .Omicron, .Nu],
    [.Delta, .Epsilon, .Delta, .Epsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Phi],
    [.Omicron, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Pi, .Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Iota, .Sigma, .Epsilon, .Nu],
    [.Lambda, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Epsilon, .Rho, .Epsilon, .Tau, .Epsilon]
  ]
theorem v1_23_pair : verseCount .Greek v1_23 = 150 ∧ verseTotal .Greek v1_23 = 18712 := ⟨rfl, rfl⟩

/-- Mark 11:3 (Pym 93, 10915). -/
def v1_24 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota, .Pi, .Eta],
    [.Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Iota, .Pi, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Omega, .Delta, .Epsilon]
  ]
theorem v1_24_pair : verseCount .Greek v1_24 = 93 ∧ verseTotal .Greek v1_24 = 10915 := ⟨rfl, rfl⟩

/-- Mark 11:4 (Pym 72, 8035). -/
def v1_25 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu],
    [.Pi, .Omega, .Lambda, .Omicron, .Nu],
    [.Delta, .Epsilon, .Delta, .Epsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Theta, .Upsilon, .Rho, .Alpha, .Nu],
    [.Epsilon, .Xi, .Omega],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Mu, .Phi, .Omicron, .Delta, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_25_pair : verseCount .Greek v1_25 = 72 ∧ verseTotal .Greek v1_25 = 8035 := ⟨rfl, rfl⟩

/-- Mark 11:5 (Pym 60, 7978). -/
def v1_26 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Omicron, .Tau, .Omega, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Lambda, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Omega, .Lambda, .Omicron, .Nu]
  ]
theorem v1_26_pair : verseCount .Greek v1_26 = 60 ∧ verseTotal .Greek v1_26 = 7978 := ⟨rfl, rfl⟩

/-- Mark 11:6 (Pym 47, 5336). -/
def v1_27 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Eta, .Kappa, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_27_pair : verseCount .Greek v1_27 = 47 ∧ verseTotal .Greek v1_27 = 5336 := ⟨rfl, rfl⟩

/-- Mark 11:7 (Pym 82, 10295). -/
def v1_28 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Omega, .Lambda, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Alpha],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Iota, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_28_pair : verseCount .Greek v1_28 = 82 ∧ verseTotal .Greek v1_28 = 10295 := ⟨rfl, rfl⟩

/-- Mark 11:8 (Pym 73, 9301). -/
def v1_29 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Tau, .Alpha],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Rho, .Omega, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Sigma, .Tau, .Iota, .Beta, .Alpha, .Delta, .Alpha, .SigmaFinal],
    [.Kappa, .Omicron, .Psi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Rho, .Omega, .Nu]
  ]
theorem v1_29_pair : verseCount .Greek v1_29 = 73 ∧ verseTotal .Greek v1_29 = 9301 := ⟨rfl, rfl⟩

/-- Mark 11:9 (Pym 82, 7768). -/
def v1_30 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Alpha, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Zeta, .Omicron, .Nu],
    [.Omega, .Sigma, .Alpha, .Nu, .Nu, .Alpha],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v1_30_pair : verseCount .Greek v1_30 = 82 ∧ verseTotal .Greek v1_30 = 7768 := ⟨rfl, rfl⟩

/-- Mark 11:10 (Pym 65, 8229). -/
def v1_31 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Mu, .Epsilon, .Nu, .Eta],
    [.Eta],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Omega, .Sigma, .Alpha, .Nu, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Psi, .Iota, .Sigma, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_31_pair : verseCount .Greek v1_31 = 65 ∧ verseTotal .Greek v1_31 = 8229 := ⟨rfl, rfl⟩

/-- Mark 11:11 (Pym 105, 10195). -/
def v1_32 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Iota, .Epsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Beta, .Lambda, .Epsilon, .Psi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Omicron, .Psi, .Epsilon],
    [.Eta, .Delta, .Eta],
    [.Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Omega, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Beta, .Eta, .Theta, .Alpha, .Nu, .Iota, .Alpha, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha]
  ]
theorem v1_32_pair : verseCount .Greek v1_32 = 105 ∧ verseTotal .Greek v1_32 = 10195 := ⟨rfl, rfl⟩

/-- Mark 11:12 (Pym 48, 4823). -/
def v1_33 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Epsilon, .Pi, .Alpha, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Beta, .Eta, .Theta, .Alpha, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Nu, .Alpha, .Sigma, .Epsilon, .Nu]
  ]
theorem v1_33_pair : verseCount .Greek v1_33 = 48 ∧ verseTotal .Greek v1_33 = 4823 := ⟨rfl, rfl⟩

/-- Mark 11:13 (Pym 114, 12802). -/
def v1_34 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omega, .Nu],
    [.Sigma, .Upsilon, .Kappa, .Eta, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Phi, .Upsilon, .Lambda, .Lambda, .Alpha],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota],
    [.Alpha, .Rho, .Alpha],
    [.Tau, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Eta, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Nu],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Phi, .Upsilon, .Lambda, .Lambda, .Alpha],
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Nu],
    [.Sigma, .Upsilon, .Kappa, .Omega, .Nu]
  ]
theorem v1_34_pair : verseCount .Greek v1_34 = 114 ∧ verseTotal .Greek v1_34 = 12802 := ⟨rfl, rfl⟩

/-- Mark 11:14 (Pym 84, 7411). -/
def v1_35 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Mu, .Eta, .Kappa, .Epsilon, .Tau, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha],
    [.Epsilon, .Kappa],
    [.Sigma, .Omicron, .Upsilon],
    [.Mu, .Eta, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Phi, .Alpha, .Gamma, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_35_pair : verseCount .Greek v1_35 = 84 ∧ verseTotal .Greek v1_35 = 7411 := ⟨rfl, rfl⟩

/-- Mark 11:15 (Pym 177, 23813). -/
def v1_36 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Iota, .Epsilon, .Rho, .Omicron, .Nu],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omega, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Tau, .Rho, .Alpha, .Pi, .Epsilon, .Zeta, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Omicron, .Lambda, .Lambda, .Upsilon, .Beta, .Iota, .Sigma, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Delta, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Pi, .Omega, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Epsilon, .Nu]
  ]
theorem v1_36_pair : verseCount .Greek v1_36 = 177 ∧ verseTotal .Greek v1_36 = 23813 := ⟨rfl, rfl⟩

/-- Mark 11:16 (Pym 42, 4035). -/
def v1_37 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Phi, .Iota, .Epsilon, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Nu, .Epsilon, .Gamma, .Kappa, .Eta],
    [.Sigma, .Kappa, .Epsilon, .Upsilon, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon]
  ]
theorem v1_37_pair : verseCount .Greek v1_37 = 42 ∧ verseTotal .Greek v1_37 = 4035 := ⟨rfl, rfl⟩

/-- Mark 11:17 (Pym 126, 11518). -/
def v1_38 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Omicron, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Eta, .SigmaFinal],
    [.Kappa, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Eta, .Kappa, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Sigma, .Pi, .Eta, .Lambda, .Alpha, .Iota, .Omicron, .Nu],
    [.Lambda, .Eta, .Sigma, .Tau, .Omega, .Nu]
  ]
theorem v1_38_pair : verseCount .Greek v1_38 = 126 ∧ verseTotal .Greek v1_38 = 11518 := ⟨rfl, rfl⟩

/-- Mark 11:18 (Pym 120, 13901). -/
def v1_39 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu],
    [.Pi, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Phi, .Omicron, .Beta, .Omicron, .Upsilon, .Nu, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Pi, .Lambda, .Eta, .Sigma, .Sigma, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Delta, .Iota, .Delta, .Alpha, .Chi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_39_pair : verseCount .Greek v1_39 = 120 ∧ verseTotal .Greek v1_39 = 13901 := ⟨rfl, rfl⟩

/-- Mark 11:19 (Pym 41, 5438). -/
def v1_40 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Omicron, .Psi, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Xi, .Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Omicron],
    [.Epsilon, .Xi, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v1_40_pair : verseCount .Greek v1_40 = 41 ∧ verseTotal .Greek v1_40 = 5438 := ⟨rfl, rfl⟩

/-- Mark 11:20 (Pym 53, 4637). -/
def v1_41 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Pi, .Rho, .Omega, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Upsilon, .Kappa, .Eta, .Nu],
    [.Epsilon, .Xi, .Eta, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Epsilon, .Kappa],
    [.Rho, .Iota, .Zeta, .Omega, .Nu]
  ]
theorem v1_41_pair : verseCount .Greek v1_41 = 53 ∧ verseTotal .Greek v1_41 = 4637 := ⟨rfl, rfl⟩

/-- Mark 11:21 (Pym 62, 5777). -/
def v1_42 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Mu, .Nu, .Eta, .Sigma, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Rho, .Alpha, .Beta, .Beta, .Iota],
    [.Iota, .Delta, .Epsilon],
    [.Eta],
    [.Sigma, .Upsilon, .Kappa, .Eta],
    [.Eta, .Nu],
    [.Kappa, .Alpha, .Tau, .Eta, .Rho, .Alpha, .Sigma, .Omega],
    [.Epsilon, .Xi, .Eta, .Rho, .Alpha, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v1_42_pair : verseCount .Greek v1_42 = 62 ∧ verseTotal .Greek v1_42 = 5777 := ⟨rfl, rfl⟩

/-- Mark 11:22 (Pym 46, 4577). -/
def v1_43 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v1_43_pair : verseCount .Greek v1_43 = 46 ∧ verseTotal .Greek v1_43 = 4577 := ⟨rfl, rfl⟩

/-- Mark 11:23 (Pym 128, 13185). -/
def v1_44 : VerseOf .Greek := [
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Nu],
    [.Epsilon, .Iota, .Pi, .Eta],
    [.Tau, .Omega],
    [.Omicron, .Rho, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Alpha, .Rho, .Theta, .Eta, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Lambda, .Eta, .Theta, .Eta, .Tau, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Delta, .Iota, .Alpha, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Eta],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Gamma, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v1_44_pair : verseCount .Greek v1_44 = 128 ∧ verseTotal .Greek v1_44 = 13185 := ⟨rfl, rfl⟩

/-- Mark 11:24 (Pym 77, 8521). -/
def v1_45 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Omicron, .Sigma, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota, .Tau, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v1_45_pair : verseCount .Greek v1_45 = 77 ∧ verseTotal .Greek v1_45 = 8521 := ⟨rfl, rfl⟩

/-- Mark 11:25 (Pym 106, 13854). -/
def v1_46 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Phi, .Iota, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota],
    [.Tau, .Iota],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Phi, .Eta],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Pi, .Tau, .Omega, .Mu, .Alpha, .Tau, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v1_46_pair : verseCount .Greek v1_46 = 106 ∧ verseTotal .Greek v1_46 = 13854 := ⟨rfl, rfl⟩

/-- Mark 11:27 (Pym 117, 13129). -/
def v1_47 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota]
  ]
theorem v1_47_pair : verseCount .Greek v1_47 = 117 ∧ verseTotal .Greek v1_47 = 13129 := ⟨rfl, rfl⟩

/-- Mark 11:28 (Pym 80, 9360). -/
def v1_48 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Nu],
    [.Pi, .Omicron, .Iota, .Alpha],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .SigmaFinal],
    [.Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Omicron, .Iota, .Eta, .SigmaFinal]
  ]
theorem v1_48_pair : verseCount .Greek v1_48 = 80 ∧ verseTotal .Greek v1_48 = 9360 := ⟨rfl, rfl⟩

/-- Mark 11:29 (Pym 89, 10430). -/
def v1_49 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Rho, .Omega, .Tau, .Eta, .Sigma, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Alpha],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Eta, .Tau, .Epsilon],
    [.Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Omicron, .Iota, .Alpha],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Omicron, .Iota, .Omega]
  ]
theorem v1_49_pair : verseCount .Greek v1_49 = 89 ∧ verseTotal .Greek v1_49 = 10430 := ⟨rfl, rfl⟩

/-- Mark 11:30 (Pym 54, 6655). -/
def v1_50 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Xi],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Eta],
    [.Epsilon, .Xi],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Eta, .Tau, .Epsilon],
    [.Mu, .Omicron, .Iota]
  ]
theorem v1_50_pair : verseCount .Greek v1_50 = 54 ∧ verseTotal .Greek v1_50 = 6655 := ⟨rfl, rfl⟩

/-- Mark 11:31 (Pym 92, 11113). -/
def v1_51 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Epsilon, .Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Iota],
    [.Epsilon, .Iota, .Pi, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Iota, .Pi, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Xi],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Epsilon, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v1_51_pair : verseCount .Greek v1_51 = 92 ∧ verseTotal .Greek v1_51 = 11113 := ⟨rfl, rfl⟩

/-- Mark 11:32 (Pym 81, 11703). -/
def v1_52 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Iota, .Pi, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Xi],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Epsilon, .Phi, .Omicron, .Beta, .Omicron, .Upsilon, .Nu, .Tau, .Omicron],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu],
    [.Alpha, .Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Iota, .Chi, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Omicron, .Nu, .Tau, .Omega, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Eta, .Nu]
  ]
theorem v1_52_pair : verseCount .Greek v1_52 = 81 ∧ verseTotal .Greek v1_52 = 11703 := ⟨rfl, rfl⟩

/-- Mark 11:33 (Pym 98, 11679). -/
def v1_53 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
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
theorem v1_53_pair : verseCount .Greek v1_53 = 98 ∧ verseTotal .Greek v1_53 = 11679 := ⟨rfl, rfl⟩

/-- Mark 12:1 (Pym 151, 14635). -/
def v1_54 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omega, .Nu, .Alpha],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Phi, .Upsilon, .Tau, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Theta, .Eta, .Kappa, .Epsilon, .Nu],
    [.Phi, .Rho, .Alpha, .Gamma, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Rho, .Upsilon, .Xi, .Epsilon, .Nu],
    [.Upsilon, .Pi, .Omicron, .Lambda, .Eta, .Nu, .Iota, .Omicron, .Nu],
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
theorem v1_54_pair : verseCount .Greek v1_54 = 151 ∧ verseTotal .Greek v1_54 = 14635 := ⟨rfl, rfl⟩

/-- Mark 12:2 (Pym 87, 13966). -/
def v1_55 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Gamma, .Epsilon, .Omega, .Rho, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Kappa, .Alpha, .Iota, .Rho, .Omega],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Epsilon, .Omega, .Rho, .Gamma, .Omega, .Nu],
    [.Lambda, .Alpha, .Beta, .Eta],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omega, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v1_55_pair : verseCount .Greek v1_55 = 87 ∧ verseTotal .Greek v1_55 = 13966 := ⟨rfl, rfl⟩

/-- Mark 12:3 (Pym 41, 2593). -/
def v1_56 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Beta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Delta, .Epsilon, .Iota, .Rho, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Kappa, .Epsilon, .Nu, .Omicron, .Nu]
  ]
theorem v1_56_pair : verseCount .Greek v1_56 = 41 ∧ verseTotal .Greek v1_56 = 2593 := ⟨rfl, rfl⟩

/-- Mark 12:4 (Pym 69, 6003). -/
def v1_57 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Iota, .Omega, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Tau, .Iota, .Mu, .Alpha, .Sigma, .Alpha, .Nu]
  ]
theorem v1_57_pair : verseCount .Greek v1_57 = 69 ∧ verseTotal .Greek v1_57 = 6003 := ⟨rfl, rfl⟩

/-- Mark 12:5 (Pym 84, 6667). -/
def v1_58 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Nu],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Delta, .Epsilon, .Rho, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Nu, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v1_58_pair : verseCount .Greek v1_58 = 84 ∧ verseTotal .Greek v1_58 = 6667 := ⟨rfl, rfl⟩

/-- Mark 12:6 (Pym 86, 10541). -/
def v1_59 : VerseOf .Greek := [
    [.Epsilon, .Tau, .Iota],
    [.Epsilon, .Nu, .Alpha],
    [.Epsilon, .Iota, .Chi, .Epsilon, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu, .Tau, .Rho, .Alpha, .Pi, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v1_59_pair : verseCount .Greek v1_59 = 86 ∧ verseTotal .Greek v1_59 = 10541 := ⟨rfl, rfl⟩

/-- Mark 12:7 (Pym 103, 10753). -/
def v1_60 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Gamma, .Epsilon, .Omega, .Rho, .Gamma, .Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Omega, .Mu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Iota, .Alpha]
  ]
theorem v1_60_pair : verseCount .Greek v1_60 = 103 ∧ verseTotal .Greek v1_60 = 10753 := ⟨rfl, rfl⟩

/-- Mark 12:8 (Pym 57, 6018). -/
def v1_61 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Beta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Beta, .Alpha, .Lambda, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Xi, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omega, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v1_61_pair : verseCount .Greek v1_61 = 57 ∧ verseTotal .Greek v1_61 = 6018 := ⟨rfl, rfl⟩

/-- Mark 12:9 (Pym 85, 10366). -/
def v1_62 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Iota],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Gamma, .Epsilon, .Omega, .Rho, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omega, .Nu, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_62_pair : verseCount .Greek v1_62 = 85 ∧ verseTotal .Greek v1_62 = 10366 := ⟨rfl, rfl⟩

/-- Mark 12:10 (Pym 89, 8953). -/
def v1_63 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Alpha, .Nu, .Epsilon, .Gamma, .Nu, .Omega, .Tau, .Epsilon],
    [.Lambda, .Iota, .Theta, .Omicron, .Nu],
    [.Omicron, .Nu],
    [.Alpha, .Pi, .Epsilon, .Delta, .Omicron, .Kappa, .Iota, .Mu, .Alpha, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .Nu],
    [.Gamma, .Omega, .Nu, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v1_63_pair : verseCount .Greek v1_63 = 89 ∧ verseTotal .Greek v1_63 = 8953 := ⟨rfl, rfl⟩

/-- Mark 12:11 (Pym 52, 5767). -/
def v1_64 : VerseOf .Greek := [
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
theorem v1_64_pair : verseCount .Greek v1_64 = 52 ∧ verseTotal .Greek v1_64 = 5767 := ⟨rfl, rfl⟩

/-- Mark 12:12 (Pym 106, 10881). -/
def v1_65 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Rho, .Alpha, .Tau, .Eta, .Sigma, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Phi, .Omicron, .Beta, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Gamma, .Nu, .Omega, .Sigma, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Omicron, .Nu]
  ]
theorem v1_65_pair : verseCount .Greek v1_65 = 106 ∧ verseTotal .Greek v1_65 = 10881 := ⟨rfl, rfl⟩

/-- Mark 12:13 (Pym 79, 12689). -/
def v1_66 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Eta, .Rho, .Omega, .Delta, .Iota, .Alpha, .Nu, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Rho, .Epsilon, .Upsilon, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omega]
  ]
theorem v1_66_pair : verseCount .Greek v1_66 = 79 ∧ verseTotal .Greek v1_66 = 12689 := ⟨rfl, rfl⟩

/-- Mark 12:14 (Pym 183, 17308). -/
def v1_67 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon],
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Lambda, .Eta, .Theta, .Eta, .SigmaFinal],
    [.Epsilon, .Iota],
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
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Pi],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Kappa, .Eta, .Nu, .Sigma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Iota],
    [.Eta],
    [.Omicron, .Upsilon],
    [.Delta, .Omega, .Mu, .Epsilon, .Nu],
    [.Eta],
    [.Mu, .Eta],
    [.Delta, .Omega, .Mu, .Epsilon, .Nu]
  ]
theorem v1_67_pair : verseCount .Greek v1_67 = 183 ∧ verseTotal .Greek v1_67 = 17308 := ⟨rfl, rfl⟩

/-- Mark 12:15 (Pym 72, 8149). -/
def v1_68 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Delta, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Upsilon, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Iota],
    [.Mu, .Epsilon],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Phi, .Epsilon, .Rho, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Omicron, .Iota],
    [.Delta, .Eta, .Nu, .Alpha, .Rho, .Iota, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Iota, .Delta, .Omega]
  ]
theorem v1_68_pair : verseCount .Greek v1_68 = 72 ∧ verseTotal .Greek v1_68 = 8149 := ⟨rfl, rfl⟩

/-- Mark 12:16 (Pym 73, 6607). -/
def v1_69 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Eta, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Eta],
    [.Epsilon, .Iota, .Kappa, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Epsilon, .Pi, .Iota, .Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v1_69_pair : verseCount .Greek v1_69 = 73 ∧ verseTotal .Greek v1_69 = 6607 := ⟨rfl, rfl⟩

/-- Mark 12:17 (Pym 81, 9638). -/
def v1_70 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Delta, .Omicron, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Zeta, .Omicron, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v1_70_pair : verseCount .Greek v1_70 = 81 ∧ verseTotal .Greek v1_70 = 9638 := ⟨rfl, rfl⟩

/-- Mark 12:18 (Pym 86, 9236). -/
def v1_71 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Sigma, .Alpha, .Delta, .Delta, .Omicron, .Upsilon, .Kappa, .Alpha, .Iota, .Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v1_71_pair : verseCount .Greek v1_71 = 86 ∧ verseTotal .Greek v1_71 = 9236 := ⟨rfl, rfl⟩

/-- Mark 12:19 (Pym 145, 14936). -/
def v1_72 : VerseOf .Greek := [
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Gamma, .Rho, .Alpha, .Psi, .Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Iota, .Pi, .Eta],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Alpha, .Phi, .Eta],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Lambda, .Alpha, .Beta, .Eta],
    [.Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Eta],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha],
    [.Tau, .Omega],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_72_pair : verseCount .Greek v1_72 = 145 ∧ verseTotal .Greek v1_72 = 14936 := ⟨rfl, rfl⟩

/-- Mark 12:20 (Pym 66, 6313). -/
def v1_73 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Theta, .Nu, .Eta, .Sigma, .Kappa, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Phi, .Eta, .Kappa, .Epsilon, .Nu],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha]
  ]
theorem v1_73_pair : verseCount .Greek v1_73 = 66 ∧ verseTotal .Greek v1_73 = 6313 := ⟨rfl, rfl⟩

/-- Mark 12:21 (Pym 68, 7817). -/
def v1_74 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Nu],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Iota, .Pi, .Omega, .Nu],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Omega, .Sigma, .Alpha, .Upsilon, .Tau, .Omega, .SigmaFinal]
  ]
theorem v1_74_pair : verseCount .Greek v1_74 = 68 ∧ verseTotal .Greek v1_74 = 7817 := ⟨rfl, rfl⟩

/-- Mark 12:22 (Pym 53, 5201). -/
def v1_75 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Phi, .Eta, .Kappa, .Alpha, .Nu],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Nu]
  ]
theorem v1_75_pair : verseCount .Greek v1_75 = 53 ∧ verseTotal .Greek v1_75 = 5201 := ⟨rfl, rfl⟩

/-- Mark 12:23 (Pym 71, 9061). -/
def v1_76 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Epsilon, .Sigma, .Chi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha]
  ]
theorem v1_76_pair : verseCount .Greek v1_76 = 71 ∧ verseTotal .Greek v1_76 = 9061 := ⟨rfl, rfl⟩

/-- Mark 12:24 (Pym 73, 8625). -/
def v1_77 : VerseOf .Greek := [
    [.Epsilon, .Phi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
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
theorem v1_77_pair : verseCount .Greek v1_77 = 73 ∧ verseTotal .Greek v1_77 = 8625 := ⟨rfl, rfl⟩

/-- Mark 12:25 (Pym 81, 8997). -/
def v1_78 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Omega, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Gamma, .Alpha, .Mu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Gamma, .Alpha, .Mu, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omega, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_78_pair : verseCount .Greek v1_78 = 81 ∧ verseTotal .Greek v1_78 = 8997 := ⟨rfl, rfl⟩

/-- Mark 12:26 (Pym 128, 17422). -/
def v1_79 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu, .Epsilon, .Gamma, .Nu, .Omega, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Beta, .Iota, .Beta, .Lambda, .Omega],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Gamma, .Omega],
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
    [.Iota, .Alpha, .Kappa, .Omega, .Beta]
  ]
theorem v1_79_pair : verseCount .Greek v1_79 = 128 ∧ verseTotal .Greek v1_79 = 17422 := ⟨rfl, rfl⟩

/-- Mark 12:27 (Pym 40, 5389). -/
def v1_80 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Zeta, .Omega, .Nu, .Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Lambda, .Upsilon],
    [.Pi, .Lambda, .Alpha, .Nu, .Alpha, .Sigma, .Theta, .Epsilon]
  ]
theorem v1_80_pair : verseCount .Greek v1_80 = 40 ∧ verseTotal .Greek v1_80 = 5389 := ⟨rfl, rfl⟩

/-- Mark 12:28 (Pym 118, 18752). -/
def v1_81 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Omega, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Sigma, .Upsilon, .Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Iota, .Delta, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta],
    [.Pi, .Rho, .Omega, .Tau, .Eta],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu]
  ]
theorem v1_81_pair : verseCount .Greek v1_81 = 118 ∧ verseTotal .Greek v1_81 = 18752 := ⟨rfl, rfl⟩

/-- Mark 12:29 (Pym 68, 7901). -/
def v1_82 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Rho, .Omega, .Tau, .Eta],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v1_82_pair : verseCount .Greek v1_82 = 68 ∧ verseTotal .Greek v1_82 = 7901 := ⟨rfl, rfl⟩

/-- Mark 12:30 (Pym 111, 12780). -/
def v1_83 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Xi],
    [.Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi],
    [.Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Psi, .Upsilon, .Chi, .Eta, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi],
    [.Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Nu, .Omicron, .Iota, .Alpha, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi],
    [.Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Sigma, .Chi, .Upsilon, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v1_83_pair : verseCount .Greek v1_83 = 111 ∧ verseTotal .Greek v1_83 = 12780 := ⟨rfl, rfl⟩

/-- Mark 12:31 (Pym 72, 10015). -/
def v1_84 : VerseOf .Greek := [
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Lambda, .Eta, .Sigma, .Iota, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v1_84_pair : verseCount .Greek v1_84 = 72 ∧ verseTotal .Greek v1_84 = 10015 := ⟨rfl, rfl⟩

/-- Mark 12:32 (Pym 88, 8733). -/
def v1_85 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon],
    [.Epsilon, .Pi],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Lambda, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_85_pair : verseCount .Greek v1_85 = 88 ∧ verseTotal .Greek v1_85 = 8733 := ⟨rfl, rfl⟩

/-- Mark 12:33 (Pym 147, 19538). -/
def v1_86 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Xi],
    [.Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi],
    [.Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi],
    [.Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Sigma, .Chi, .Upsilon, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Lambda, .Eta, .Sigma, .Iota, .Omicron, .Nu],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Lambda, .Omicron, .Kappa, .Alpha, .Upsilon, .Tau, .Omega, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Upsilon, .Sigma, .Iota, .Omega, .Nu]
  ]
theorem v1_86_pair : verseCount .Greek v1_86 = 147 ∧ verseTotal .Greek v1_86 = 19538 := ⟨rfl, rfl⟩

/-- Mark 12:34 (Pym 115, 14483). -/
def v1_87 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Delta, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Nu, .Omicron, .Upsilon, .Nu, .Epsilon, .Chi, .Omega, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Upsilon],
    [.Mu, .Alpha, .Kappa, .Rho, .Alpha, .Nu],
    [.Epsilon, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Epsilon, .Tau, .Omicron, .Lambda, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Rho, .Omega, .Tau, .Eta, .Sigma, .Alpha, .Iota]
  ]
theorem v1_87_pair : verseCount .Greek v1_87 = 115 ∧ verseTotal .Greek v1_87 = 14483 := ⟨rfl, rfl⟩

/-- Mark 12:35 (Pym 90, 10973). -/
def v1_88 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Pi, .Omega, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v1_88_pair : verseCount .Greek v1_88 = 90 ∧ verseTotal .Greek v1_88 = 10973 := ⟨rfl, rfl⟩

/-- Mark 12:36 (Pym 109, 20733). -/
def v1_89 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omega],
    [.Alpha, .Gamma, .Iota, .Omega],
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
theorem v1_89_pair : verseCount .Greek v1_89 = 109 ∧ verseTotal .Greek v1_89 = 20733 := ⟨rfl, rfl⟩

/-- Mark 12:37 (Pym 78, 10167). -/
def v1_90 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Theta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Omicron, .Lambda, .Upsilon, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Delta, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v1_90_pair : verseCount .Greek v1_90 = 78 ∧ verseTotal .Greek v1_90 = 10167 := ⟨rfl, rfl⟩

/-- Mark 12:38 (Pym 102, 11503). -/
def v1_91 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Delta, .Iota, .Delta, .Alpha, .Chi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Theta, .Epsilon, .Lambda, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Sigma, .Tau, .Omicron, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v1_91_pair : verseCount .Greek v1_91 = 102 ∧ verseTotal .Greek v1_91 = 11503 := ⟨rfl, rfl⟩

/-- Mark 12:39 (Pym 62, 6881). -/
def v1_92 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Kappa, .Alpha, .Theta, .Epsilon, .Delta, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Kappa, .Lambda, .Iota, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon, .Iota, .Pi, .Nu, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_92_pair : verseCount .Greek v1_92 = 62 ∧ verseTotal .Greek v1_92 = 6881 := ⟨rfl, rfl⟩

/-- Mark 12:40 (Pym 91, 11049). -/
def v1_93 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Theta, .Iota, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Chi, .Eta, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Mu, .Alpha, .Kappa, .Rho, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Lambda, .Eta, .Mu, .Psi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Rho, .Iota, .Mu, .Alpha]
  ]
theorem v1_93_pair : verseCount .Greek v1_93 = 91 ∧ verseTotal .Greek v1_93 = 11049 := ⟨rfl, rfl⟩

/-- Mark 12:41 (Pym 108, 10731). -/
def v1_94 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Nu, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Gamma, .Alpha, .Zeta, .Omicron, .Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Theta, .Epsilon, .Omega, .Rho, .Epsilon, .Iota],
    [.Pi, .Omega, .SigmaFinal],
    [.Omicron],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Chi, .Alpha, .Lambda, .Kappa, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Gamma, .Alpha, .Zeta, .Omicron, .Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .Iota],
    [.Epsilon, .Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha]
  ]
theorem v1_94_pair : verseCount .Greek v1_94 = 108 ∧ verseTotal .Greek v1_94 = 10731 := ⟨rfl, rfl⟩

/-- Mark 12:42 (Pym 51, 5665). -/
def v1_95 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Mu, .Iota, .Alpha],
    [.Chi, .Eta, .Rho, .Alpha],
    [.Pi, .Tau, .Omega, .Chi, .Eta],
    [.Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Nu],
    [.Lambda, .Epsilon, .Pi, .Tau, .Alpha],
    [.Delta, .Upsilon, .Omicron],
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Omicron, .Delta, .Rho, .Alpha, .Nu, .Tau, .Eta, .SigmaFinal]
  ]
theorem v1_95_pair : verseCount .Greek v1_95 = 51 ∧ verseTotal .Greek v1_95 = 5665 := ⟨rfl, rfl⟩

/-- Mark 12:43 (Pym 122, 15822). -/
def v1_96 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Eta],
    [.Chi, .Eta, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Eta],
    [.Pi, .Tau, .Omega, .Chi, .Eta],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Nu],
    [.Tau, .Omega, .Nu],
    [.Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Gamma, .Alpha, .Zeta, .Omicron, .Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Iota, .Omicron, .Nu]
  ]
theorem v1_96_pair : verseCount .Greek v1_96 = 122 ∧ verseTotal .Greek v1_96 = 15822 := ⟨rfl, rfl⟩

/-- Mark 12:44 (Pym 100, 11889). -/
def v1_97 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Beta, .Alpha, .Lambda, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Omicron, .Sigma, .Alpha],
    [.Epsilon, .Iota, .Chi, .Epsilon, .Nu],
    [.Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Nu],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Beta, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v1_97_pair : verseCount .Greek v1_97 = 100 ∧ verseTotal .Greek v1_97 = 11889 := ⟨rfl, rfl⟩

/-- Mark 13:1 (Pym 101, 11097). -/
def v1_98 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon],
    [.Iota, .Delta, .Epsilon],
    [.Pi, .Omicron, .Tau, .Alpha, .Pi, .Omicron, .Iota],
    [.Lambda, .Iota, .Theta, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Tau, .Alpha, .Pi, .Alpha, .Iota],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Alpha, .Iota]
  ]
theorem v1_98_pair : verseCount .Greek v1_98 = 101 ∧ verseTotal .Greek v1_98 = 11097 := ⟨rfl, rfl⟩

/-- Mark 13:2 (Pym 90, 9430). -/
def v1_99 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Alpha, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Alpha, .Phi, .Epsilon, .Theta, .Eta],
    [.Omega, .Delta, .Epsilon],
    [.Lambda, .Iota, .Theta, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Lambda, .Iota, .Theta, .Omicron, .Nu],
    [.Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Upsilon, .Theta, .Eta]
  ]
theorem v1_99_pair : verseCount .Greek v1_99 = 90 ∧ verseTotal .Greek v1_99 = 9430 := ⟨rfl, rfl⟩

/-- Mark 13:3 (Pym 108, 12910). -/
def v1_100 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Nu, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau],
    [.Iota, .Delta, .Iota, .Alpha, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .Alpha, .SigmaFinal]
  ]
theorem v1_100_pair : verseCount .Greek v1_100 = 108 ∧ verseTotal .Greek v1_100 = 12910 := ⟨rfl, rfl⟩

/-- Mark 13:4 (Pym 68, 6578). -/
def v1_101 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota],
    [.Tau, .Omicron],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Eta],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Sigma, .Upsilon, .Nu, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha]
  ]
theorem v1_101_pair : verseCount .Greek v1_101 = 68 ∧ verseTotal .Greek v1_101 = 6578 := ⟨rfl, rfl⟩

/-- Mark 13:5 (Pym 50, 4593). -/
def v1_102 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Lambda, .Alpha, .Nu, .Eta, .Sigma, .Eta]
  ]
theorem v1_102_pair : verseCount .Greek v1_102 = 50 ∧ verseTotal .Greek v1_102 = 4593 := ⟨rfl, rfl⟩

/-- Mark 13:6 (Pym 70, 7533). -/
def v1_103 : VerseOf .Greek := [
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Lambda, .Alpha, .Nu, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v1_103_pair : verseCount .Greek v1_103 = 70 ∧ verseTotal .Greek v1_103 = 7533 := ⟨rfl, rfl⟩

/-- Mark 13:7 (Pym 72, 6871). -/
def v1_104 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Eta, .Tau, .Epsilon],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Mu, .Omega, .Nu],
    [.Mu, .Eta],
    [.Theta, .Rho, .Omicron, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Delta, .Epsilon, .Iota],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon, .Pi, .Omega],
    [.Tau, .Omicron],
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal]
  ]
theorem v1_104_pair : verseCount .Greek v1_104 = 72 ∧ verseTotal .Greek v1_104 = 6871 := ⟨rfl, rfl⟩

/-- Mark 13:8 (Pym 100, 9031). -/
def v1_105 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Theta, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi],
    [.Epsilon, .Theta, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Sigma, .Epsilon, .Iota, .Sigma, .Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Lambda, .Iota, .Mu, .Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Eta],
    [.Omega, .Delta, .Iota, .Nu, .Omega, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha]
  ]
theorem v1_105_pair : verseCount .Greek v1_105 = 100 ∧ verseTotal .Greek v1_105 = 9031 := ⟨rfl, rfl⟩

/-- Mark 13:9 (Pym 135, 14580). -/
def v1_106 : VerseOf .Greek := [
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omega, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Delta, .Rho, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Alpha, .SigmaFinal],
    [.Delta, .Alpha, .Rho, .Eta, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Eta, .Gamma, .Epsilon, .Mu, .Omicron, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Omega, .Nu],
    [.Sigma, .Tau, .Alpha, .Theta, .Eta, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_106_pair : verseCount .Greek v1_106 = 135 ∧ verseTotal .Greek v1_106 = 14580 := ⟨rfl, rfl⟩

/-- Mark 13:10 (Pym 48, 4623). -/
def v1_107 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Delta, .Epsilon, .Iota],
    [.Kappa, .Eta, .Rho, .Upsilon, .Chi, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu]
  ]
theorem v1_107_pair : verseCount .Greek v1_107 = 48 ∧ verseTotal .Greek v1_107 = 4623 := ⟨rfl, rfl⟩

/-- Mark 13:11 (Pym 137, 12801). -/
def v1_108 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Alpha, .Gamma, .Omega, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Pi, .Rho, .Omicron, .Mu, .Epsilon, .Rho, .Iota, .Mu, .Nu, .Alpha, .Tau, .Epsilon],
    [.Tau, .Iota],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Eta, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron],
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Omicron, .Theta, .Eta],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Tau, .Eta],
    [.Omega, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu]
  ]
theorem v1_108_pair : verseCount .Greek v1_108 = 137 ∧ verseTotal .Greek v1_108 = 12801 := ⟨rfl, rfl⟩

/-- Mark 13:12 (Pym 102, 10022). -/
def v1_109 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Gamma, .Omicron, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omega, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_109_pair : verseCount .Greek v1_109 = 102 ∧ verseTotal .Greek v1_109 = 10022 := ⟨rfl, rfl⟩

/-- Mark 13:13 (Pym 75, 8635). -/
def v1_110 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Mu, .Iota, .Sigma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Upsilon, .Pi, .Omicron, .Mu, .Epsilon, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Omega, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_110_pair : verseCount .Greek v1_110 = 75 ∧ verseTotal .Greek v1_110 = 8635 := ⟨rfl, rfl⟩

/-- Mark 13:14 (Pym 103, 14153). -/
def v1_111 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Iota, .Delta, .Eta, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Beta, .Delta, .Epsilon, .Lambda, .Upsilon, .Gamma, .Mu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Rho, .Eta, .Mu, .Omega, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Omicron, .Tau, .Alpha],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Delta, .Epsilon, .Iota],
    [.Omicron],
    [.Alpha, .Nu, .Alpha, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omega, .Nu],
    [.Nu, .Omicron, .Epsilon, .Iota, .Tau, .Omega],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha],
    [.Phi, .Epsilon, .Upsilon, .Gamma, .Epsilon, .Tau, .Omega, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Omicron, .Rho, .Eta]
  ]
theorem v1_111_pair : verseCount .Greek v1_111 = 103 ∧ verseTotal .Greek v1_111 = 14153 := ⟨rfl, rfl⟩

/-- Mark 13:15 (Pym 59, 7677). -/
def v1_112 : VerseOf .Greek := [
    [.Omicron],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Tau, .Omega],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Alpha, .Tau, .Omega],
    [.Tau, .Iota],
    [.Alpha, .Rho, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_112_pair : verseCount .Greek v1_112 = 59 ∧ verseTotal .Greek v1_112 = 7677 := ⟨rfl, rfl⟩

/-- Mark 13:16 (Pym 56, 7319). -/
def v1_113 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Rho, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Tau, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Alpha, .Rho, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_113_pair : verseCount .Greek v1_113 = 56 ∧ verseTotal .Greek v1_113 = 7319 := ⟨rfl, rfl⟩

/-- Mark 13:17 (Pym 65, 5865). -/
def v1_114 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Gamma, .Alpha, .Sigma, .Tau, .Rho, .Iota],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Theta, .Eta, .Lambda, .Alpha, .Zeta, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v1_114_pair : verseCount .Greek v1_114 = 65 ∧ verseTotal .Greek v1_114 = 5865 := ⟨rfl, rfl⟩

/-- Mark 13:18 (Pym 33, 3944). -/
def v1_115 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Delta, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Chi, .Epsilon, .Iota, .Mu, .Omega, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v1_115_pair : verseCount .Greek v1_115 = 33 ∧ verseTotal .Greek v1_115 = 3944 := ⟨rfl, rfl⟩

/-- Mark 13:19 (Pym 101, 10529). -/
def v1_116 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Theta, .Lambda, .Iota, .Psi, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Alpha],
    [.Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .Alpha, .Upsilon, .Tau, .Eta],
    [.Alpha, .Pi],
    [.Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Kappa, .Tau, .Iota, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Eta, .Nu],
    [.Epsilon, .Kappa, .Tau, .Iota, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v1_116_pair : verseCount .Greek v1_116 = 101 ∧ verseTotal .Greek v1_116 = 10529 := ⟨rfl, rfl⟩

/-- Mark 13:20 (Pym 101, 10617). -/
def v1_117 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Kappa, .Omicron, .Lambda, .Omicron, .Beta, .Omega, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu],
    [.Epsilon, .Sigma, .Omega, .Theta, .Eta],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Sigma, .Alpha, .Rho, .Xi],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Kappa, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Epsilon, .Xi, .Alpha, .Tau, .Omicron],
    [.Epsilon, .Kappa, .Omicron, .Lambda, .Omicron, .Beta, .Omega, .Sigma, .Epsilon, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal]
  ]
theorem v1_117_pair : verseCount .Greek v1_117 = 101 ∧ verseTotal .Greek v1_117 = 10617 := ⟨rfl, rfl⟩

/-- Mark 13:21 (Pym 53, 5665). -/
def v1_118 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota, .Pi, .Eta],
    [.Iota, .Delta, .Epsilon],
    [.Omega, .Delta, .Epsilon],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Iota, .Delta, .Epsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Mu, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon]
  ]
theorem v1_118_pair : verseCount .Greek v1_118 = 53 ∧ verseTotal .Greek v1_118 = 5665 := ⟨rfl, rfl⟩

/-- Mark 13:22 (Pym 106, 12473). -/
def v1_119 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omega, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Epsilon, .Rho, .Alpha, .Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Alpha, .Pi, .Omicron, .Pi, .Lambda, .Alpha, .Nu, .Alpha, .Nu],
    [.Epsilon, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Kappa, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_119_pair : verseCount .Greek v1_119 = 106 ∧ verseTotal .Greek v1_119 = 12473 := ⟨rfl, rfl⟩

/-- Mark 13:23 (Pym 32, 2417). -/
def v1_120 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .Epsilon, .Iota, .Rho, .Eta, .Kappa, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha]
  ]
theorem v1_120_pair : verseCount .Greek v1_120 = 32 ∧ verseTotal .Greek v1_120 = 2417 := ⟨rfl, rfl⟩

/-- Mark 13:24 (Pym 94, 8564). -/
def v1_121 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Theta, .Lambda, .Iota, .Psi, .Iota, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta, .Nu],
    [.Omicron],
    [.Eta, .Lambda, .Iota, .Omicron, .SigmaFinal],
    [.Sigma, .Kappa, .Omicron, .Tau, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Sigma, .Epsilon, .Lambda, .Eta, .Nu, .Eta],
    [.Omicron, .Upsilon],
    [.Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Phi, .Epsilon, .Gamma, .Gamma, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v1_121_pair : verseCount .Greek v1_121 = 94 ∧ verseTotal .Greek v1_121 = 8564 := ⟨rfl, rfl⟩

/-- Mark 13:25 (Pym 82, 8122). -/
def v1_122 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Sigma, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Pi, .Iota, .Pi, .Tau, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Alpha, .Lambda, .Epsilon, .Upsilon, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v1_122_pair : verseCount .Greek v1_122 = 82 ∧ verseTotal .Greek v1_122 = 8122 := ⟨rfl, rfl⟩

/-- Mark 13:26 (Pym 77, 9620). -/
def v1_123 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Omicron, .Psi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Nu, .Epsilon, .Phi, .Epsilon, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Omega, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal]
  ]
theorem v1_123_pair : verseCount .Greek v1_123 = 77 ∧ verseTotal .Greek v1_123 = 9620 := ⟨rfl, rfl⟩

/-- Mark 13:27 (Pym 98, 13308). -/
def v1_124 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Upsilon, .Nu, .Alpha, .Xi, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Kappa, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Omega, .Nu],
    [.Alpha, .Nu, .Epsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Kappa, .Rho, .Omicron, .Upsilon],
    [.Gamma, .Eta, .SigmaFinal],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Kappa, .Rho, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon]
  ]
theorem v1_124_pair : verseCount .Greek v1_124 = 98 ∧ verseTotal .Greek v1_124 = 13308 := ⟨rfl, rfl⟩

/-- Mark 13:28 (Pym 107, 10989). -/
def v1_125 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Kappa, .Eta, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Eta, .Delta, .Eta],
    [.Omicron],
    [.Kappa, .Lambda, .Alpha, .Delta, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Alpha, .Lambda, .Omicron, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Phi, .Upsilon, .Eta],
    [.Tau, .Alpha],
    [.Phi, .Upsilon, .Lambda, .Lambda, .Alpha],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v1_125_pair : verseCount .Greek v1_125 = 107 ∧ verseTotal .Greek v1_125 = 10989 := ⟨rfl, rfl⟩

/-- Mark 13:29 (Pym 66, 8199). -/
def v1_126 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Iota, .Delta, .Eta, .Tau, .Epsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Gamma, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Alpha],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Theta, .Upsilon, .Rho, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v1_126_pair : verseCount .Greek v1_126 = 66 ∧ verseTotal .Greek v1_126 = 8199 := ⟨rfl, rfl⟩

/-- Mark 13:30 (Pym 61, 6585). -/
def v1_127 : VerseOf .Greek := [
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Theta, .Eta],
    [.Eta],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Mu, .Epsilon, .Chi, .Rho, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v1_127_pair : verseCount .Greek v1_127 = 61 ∧ verseTotal .Greek v1_127 = 6585 := ⟨rfl, rfl⟩

/-- Mark 13:31 (Pym 56, 4815). -/
def v1_128 : VerseOf .Greek := [
    [.Omicron],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Gamma, .Eta],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v1_128_pair : verseCount .Greek v1_128 = 56 ∧ verseTotal .Greek v1_128 = 4815 := ⟨rfl, rfl⟩

/-- Mark 13:32 (Pym 81, 7817). -/
def v1_129 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta, .SigmaFinal],
    [.Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Omega, .Rho, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Delta, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho]
  ]
theorem v1_129_pair : verseCount .Greek v1_129 = 81 ∧ verseTotal .Greek v1_129 = 7817 := ⟨rfl, rfl⟩

/-- Mark 13:33 (Pym 45, 3856). -/
def v1_130 : VerseOf .Greek := [
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Gamma, .Rho, .Upsilon, .Pi, .Nu, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Omicron],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v1_130_pair : verseCount .Greek v1_130 = 45 ∧ verseTotal .Greek v1_130 = 3856 := ⟨rfl, rfl⟩

/-- Mark 13:34 (Pym 120, 17147). -/
def v1_131 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Delta, .Eta, .Mu, .Omicron, .SigmaFinal],
    [.Alpha, .Phi, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omega],
    [.Tau, .Omicron],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Theta, .Upsilon, .Rho, .Omega, .Rho, .Omega],
    [.Epsilon, .Nu, .Epsilon, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Tau, .Omicron],
    [.Iota, .Nu, .Alpha],
    [.Gamma, .Rho, .Eta, .Gamma, .Omicron, .Rho, .Eta]
  ]
theorem v1_131_pair : verseCount .Greek v1_131 = 120 ∧ verseTotal .Greek v1_131 = 17147 := ⟨rfl, rfl⟩

/-- Mark 13:35 (Pym 88, 10442). -/
def v1_132 : VerseOf .Greek := [
    [.Gamma, .Rho, .Eta, .Gamma, .Omicron, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Omicron, .Psi, .Epsilon],
    [.Eta],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Nu, .Upsilon, .Kappa, .Tau, .Iota, .Omicron, .Nu],
    [.Eta],
    [.Alpha, .Lambda, .Epsilon, .Kappa, .Tau, .Omicron, .Rho, .Omicron, .Phi, .Omega, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Eta],
    [.Pi, .Rho, .Omega, .Iota]
  ]
theorem v1_132_pair : verseCount .Greek v1_132 = 88 ∧ verseTotal .Greek v1_132 = 10442 := ⟨rfl, rfl⟩

/-- Mark 13:36 (Pym 34, 3990). -/
def v1_133 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Xi, .Alpha, .Iota, .Phi, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Upsilon, .Rho, .Eta],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Upsilon, .Delta, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v1_133_pair : verseCount .Greek v1_133 = 34 ∧ verseTotal .Greek v1_133 = 3990 := ⟨rfl, rfl⟩

/-- Mark 13:37 (Pym 30, 3200). -/
def v1_134 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Gamma, .Rho, .Eta, .Gamma, .Omicron, .Rho, .Epsilon, .Iota, .Tau, .Epsilon]
  ]
theorem v1_134_pair : verseCount .Greek v1_134 = 30 ∧ verseTotal .Greek v1_134 = 3200 := ⟨rfl, rfl⟩

/-- Mark 14:1 (Pym 107, 11708). -/
def v1_135 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Sigma, .Chi, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Alpha, .Zeta, .Upsilon, .Mu, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Delta, .Upsilon, .Omicron],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Delta, .Omicron, .Lambda, .Omega],
    [.Kappa, .Rho, .Alpha, .Tau, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v1_135_pair : verseCount .Greek v1_135 = 107 ∧ verseTotal .Greek v1_135 = 11708 := ⟨rfl, rfl⟩

/-- Mark 14:2 (Pym 45, 4302). -/
def v1_136 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Omicron, .Rho, .Tau, .Eta],
    [.Mu, .Eta, .Pi, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Theta, .Omicron, .Rho, .Upsilon, .Beta, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon]
  ]
theorem v1_136_pair : verseCount .Greek v1_136 = 45 ∧ verseTotal .Greek v1_136 = 4302 := ⟨rfl, rfl⟩

/-- Mark 14:3 (Pym 164, 20566). -/
def v1_137 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Beta, .Eta, .Theta, .Alpha, .Nu, .Iota, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Pi, .Rho, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Alpha, .Lambda, .Alpha, .Beta, .Alpha, .Sigma, .Tau, .Rho, .Omicron, .Nu],
    [.Mu, .Upsilon, .Rho, .Omicron, .Upsilon],
    [.Nu, .Alpha, .Rho, .Delta, .Omicron, .Upsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Kappa, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Upsilon, .Tau, .Epsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Tau, .Rho, .Iota, .Psi, .Alpha, .Sigma, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Lambda, .Alpha, .Beta, .Alpha, .Sigma, .Tau, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Chi, .Epsilon, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .SigmaFinal]
  ]
theorem v1_137_pair : verseCount .Greek v1_137 = 164 ∧ verseTotal .Greek v1_137 = 20566 := ⟨rfl, rfl⟩

/-- Mark 14:4 (Pym 67, 8195). -/
def v1_138 : VerseOf .Greek := [
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Nu, .Alpha, .Kappa, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Iota],
    [.Eta],
    [.Alpha, .Pi, .Omega, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Upsilon, .Rho, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu]
  ]
theorem v1_138_pair : verseCount .Greek v1_138 = 67 ∧ verseTotal .Greek v1_138 = 8195 := ⟨rfl, rfl⟩

/-- Mark 14:5 (Pym 92, 11881). -/
def v1_139 : VerseOf .Greek := [
    [.Eta, .Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Mu, .Upsilon, .Rho, .Omicron, .Nu],
    [.Pi, .Rho, .Alpha, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Pi, .Alpha, .Nu, .Omega],
    [.Delta, .Eta, .Nu, .Alpha, .Rho, .Iota, .Omega, .Nu],
    [.Tau, .Rho, .Iota, .Alpha, .Kappa, .Omicron, .Sigma, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Tau, .Omega, .Chi, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Epsilon, .Beta, .Rho, .Iota, .Mu, .Omega, .Nu, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Eta]
  ]
theorem v1_139_pair : verseCount .Greek v1_139 = 92 ∧ verseTotal .Greek v1_139 = 11881 := ⟨rfl, rfl⟩

/-- Mark 14:6 (Pym 68, 6904). -/
def v1_140 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Phi, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Kappa, .Omicron, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Eta, .Rho, .Gamma, .Alpha, .Sigma, .Alpha, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota]
  ]
theorem v1_140_pair : verseCount .Greek v1_140 = 68 ∧ verseTotal .Greek v1_140 = 6904 := ⟨rfl, rfl⟩

/-- Mark 14:7 (Pym 89, 12348). -/
def v1_141 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Tau, .Omega, .Chi, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Epsilon, .Theta],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Theta, .Epsilon, .Lambda, .Eta, .Tau, .Epsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Upsilon],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Mu, .Epsilon],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon]
  ]
theorem v1_141_pair : verseCount .Greek v1_141 = 89 ∧ verseTotal .Greek v1_141 = 12348 := ⟨rfl, rfl⟩

/-- Mark 14:8 (Pym 56, 6245). -/
def v1_142 : VerseOf .Greek := [
    [.Omicron],
    [.Epsilon, .Sigma, .Chi, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Nu],
    [.Mu, .Upsilon, .Rho, .Iota, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Nu, .Tau, .Alpha, .Phi, .Iota, .Alpha, .Sigma, .Mu, .Omicron, .Nu]
  ]
theorem v1_142_pair : verseCount .Greek v1_142 = 56 ∧ verseTotal .Greek v1_142 = 6245 := ⟨rfl, rfl⟩

/-- Mark 14:9 (Pym 101, 9461). -/
def v1_143 : VerseOf .Greek := [
    [.Alpha, .Mu, .Eta, .Nu],
    [.Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Kappa, .Eta, .Rho, .Upsilon, .Chi, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Lambda, .Alpha, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Nu, .Eta, .Mu, .Omicron, .Sigma, .Upsilon, .Nu, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v1_143_pair : verseCount .Greek v1_143 = 101 ∧ verseTotal .Greek v1_143 = 9461 := ⟨rfl, rfl⟩

/-- Mark 14:10 (Pym 75, 8898). -/
def v1_144 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .SigmaFinal],
    [.Iota, .Sigma, .Kappa, .Alpha, .Rho, .Iota, .Omega, .Theta],
    [.Omicron],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_144_pair : verseCount .Greek v1_144 = 75 ∧ verseTotal .Greek v1_144 = 8898 := ⟨rfl, rfl⟩

/-- Mark 14:11 (Pym 87, 9736). -/
def v1_145 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Alpha, .Rho, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Nu, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Zeta, .Eta, .Tau, .Epsilon, .Iota],
    [.Pi, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Kappa, .Alpha, .Iota, .Rho, .Omega, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Iota]
  ]
theorem v1_145_pair : verseCount .Greek v1_145 = 87 ∧ verseTotal .Greek v1_145 = 9736 := ⟨rfl, rfl⟩

/-- Mark 14:12 (Pym 110, 15384). -/
def v1_146 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Pi, .Rho, .Omega, .Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Zeta, .Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Sigma, .Chi, .Alpha],
    [.Epsilon, .Theta, .Upsilon, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Phi, .Alpha, .Gamma, .Eta, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Sigma, .Chi, .Alpha]
  ]
theorem v1_146_pair : verseCount .Greek v1_146 = 110 ∧ verseTotal .Greek v1_146 = 15384 := ⟨rfl, rfl⟩

/-- Mark 14:13 (Pym 125, 15180). -/
def v1_147 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Delta, .Upsilon, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Alpha, .Nu, .Tau, .Eta, .Sigma, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Kappa, .Epsilon, .Rho, .Alpha, .Mu, .Iota, .Omicron, .Nu],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Tau, .Alpha, .Zeta, .Omega, .Nu],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v1_147_pair : verseCount .Greek v1_147 = 125 ∧ verseTotal .Greek v1_147 = 15180 := ⟨rfl, rfl⟩

/-- Mark 14:14 (Pym 108, 13533). -/
def v1_148 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Eta],
    [.Epsilon, .Iota, .Pi, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omega],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Epsilon, .Sigma, .Pi, .Omicron, .Tau, .Eta],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Pi, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Upsilon, .Mu, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Sigma, .Chi, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Phi, .Alpha, .Gamma, .Omega]
  ]
theorem v1_148_pair : verseCount .Greek v1_148 = 108 ∧ verseTotal .Greek v1_148 = 13533 := ⟨rfl, rfl⟩

/-- Mark 14:15 (Pym 68, 5107). -/
def v1_149 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Delta, .Epsilon, .Iota, .Xi, .Epsilon, .Iota],
    [.Alpha, .Nu, .Alpha, .Gamma, .Alpha, .Iota, .Omicron, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Rho, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Eta, .Mu, .Iota, .Nu]
  ]
theorem v1_149_pair : verseCount .Greek v1_149 = 68 ∧ verseTotal .Greek v1_149 = 5107 := ⟨rfl, rfl⟩

/-- Mark 14:16 (Pym 81, 6503). -/
def v1_150 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Sigma, .Chi, .Alpha]
  ]
theorem v1_150_pair : verseCount .Greek v1_150 = 81 ∧ verseTotal .Greek v1_150 = 6503 := ⟨rfl, rfl⟩

/-- Mark 14:17 (Pym 37, 4794). -/
def v1_151 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Psi, .Iota, .Alpha, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha]
  ]
theorem v1_151_pair : verseCount .Greek v1_151 = 37 ∧ verseTotal .Greek v1_151 = 4794 := ⟨rfl, rfl⟩

/-- Mark 14:18 (Pym 92, 11884). -/
def v1_152 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Theta, .Iota, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Mu, .Epsilon],
    [.Omicron],
    [.Epsilon, .Sigma, .Theta, .Iota, .Omega, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon]
  ]
theorem v1_152_pair : verseCount .Greek v1_152 = 92 ∧ verseTotal .Greek v1_152 = 11884 := ⟨rfl, rfl⟩

/-- Mark 14:19 (Pym 46, 4887). -/
def v1_153 : VerseOf .Greek := [
    [.Eta, .Rho, .Xi, .Alpha, .Nu, .Tau, .Omicron],
    [.Lambda, .Upsilon, .Pi, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega]
  ]
theorem v1_153_pair : verseCount .Greek v1_153 = 46 ∧ verseTotal .Greek v1_153 = 4887 := ⟨rfl, rfl⟩

/-- Mark 14:20 (Pym 59, 6749). -/
def v1_154 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Omicron],
    [.Epsilon, .Mu, .Beta, .Alpha, .Pi, .Tau, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Tau, .Rho, .Upsilon, .Beta, .Lambda, .Iota, .Omicron, .Nu]
  ]
theorem v1_154_pair : verseCount .Greek v1_154 = 59 ∧ verseTotal .Greek v1_154 = 6749 := ⟨rfl, rfl⟩

/-- Mark 14:21 (Pym 141, 19373). -/
def v1_155 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Mu, .Epsilon, .Nu],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omega],
    [.Delta, .Iota],
    [.Omicron, .Upsilon],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Iota, .Delta, .Omicron, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Theta, .Eta],
    [.Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v1_155_pair : verseCount .Greek v1_155 = 141 ∧ verseTotal .Greek v1_155 = 19373 := ⟨rfl, rfl⟩

/-- Mark 14:22 (Pym 91, 11754). -/
def v1_156 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Theta, .Iota, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Lambda, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v1_156_pair : verseCount .Greek v1_156 = 91 ∧ verseTotal .Greek v1_156 = 11754 := ⟨rfl, rfl⟩

/-- Mark 14:23 (Pym 61, 7610). -/
def v1_157 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Pi, .Omicron, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Omicron, .Nu],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v1_157_pair : verseCount .Greek v1_157 = 61 ∧ verseTotal .Greek v1_157 = 7610 := ⟨rfl, rfl⟩

/-- Mark 14:24 (Pym 68, 7992). -/
def v1_158 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Eta, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Kappa, .Chi, .Upsilon, .Nu, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu]
  ]
theorem v1_158_pair : verseCount .Greek v1_158 = 68 ∧ verseTotal .Greek v1_158 = 7992 := ⟨rfl, rfl⟩

/-- Mark 14:25 (Pym 108, 13010). -/
def v1_159 : VerseOf .Greek := [
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Pi, .Iota, .Omega],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Nu, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omicron, .Upsilon],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta, .SigmaFinal],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Pi, .Iota, .Nu, .Omega],
    [.Kappa, .Alpha, .Iota, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v1_159_pair : verseCount .Greek v1_159 = 108 ∧ verseTotal .Greek v1_159 = 13010 := ⟨rfl, rfl⟩

/-- Mark 14:26 (Pym 38, 4588). -/
def v1_160 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Nu, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Iota, .Omega, .Nu]
  ]
theorem v1_160_pair : verseCount .Greek v1_160 = 38 ∧ verseTotal .Greek v1_160 = 4588 := ⟨rfl, rfl⟩

/-- Mark 14:27 (Pym 104, 9021). -/
def v1_161 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Tau, .Alpha, .Xi, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Mu, .Epsilon, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Alpha],
    [.Delta, .Iota, .Alpha, .Sigma, .Kappa, .Omicron, .Rho, .Pi, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v1_161_pair : verseCount .Greek v1_161 = 104 ∧ verseTotal .Greek v1_161 = 9021 := ⟨rfl, rfl⟩

/-- Mark 14:28 (Pym 46, 3475). -/
def v1_162 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Mu, .Epsilon],
    [.Pi, .Rho, .Omicron, .Alpha, .Xi, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .Nu]
  ]
theorem v1_162_pair : verseCount .Greek v1_162 = 46 ∧ verseTotal .Greek v1_162 = 3475 := ⟨rfl, rfl⟩

/-- Mark 14:29 (Pym 53, 6053). -/
def v1_163 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Phi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Omega]
  ]
theorem v1_163_pair : verseCount .Greek v1_163 = 53 ∧ verseTotal .Greek v1_163 = 6053 := ⟨rfl, rfl⟩

/-- Mark 14:30 (Pym 91, 10971). -/
def v1_164 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Upsilon],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Eta],
    [.Nu, .Upsilon, .Kappa, .Tau, .Iota],
    [.Pi, .Rho, .Iota, .Nu],
    [.Eta],
    [.Delta, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Epsilon, .Kappa, .Tau, .Omicron, .Rho, .Alpha],
    [.Phi, .Omega, .Nu, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Rho, .Iota, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Alpha, .Pi, .Alpha, .Rho, .Nu, .Eta, .Sigma, .Eta]
  ]
theorem v1_164_pair : verseCount .Greek v1_164 = 91 ∧ verseTotal .Greek v1_164 = 10971 := ⟨rfl, rfl⟩

/-- Mark 14:31 (Pym 83, 7928). -/
def v1_165 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa, .Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omega, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon, .Eta],
    [.Mu, .Epsilon],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Epsilon, .Iota, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Sigma, .Epsilon],
    [.Alpha, .Pi, .Alpha, .Rho, .Nu, .Eta, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Omega, .Sigma, .Alpha, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu]
  ]
theorem v1_165_pair : verseCount .Greek v1_165 = 83 ∧ verseTotal .Greek v1_165 = 7928 := ⟨rfl, rfl⟩

/-- Mark 14:32 (Pym 88, 10939). -/
def v1_166 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Omega, .Rho, .Iota, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Gamma, .Epsilon, .Theta, .Sigma, .Eta, .Mu, .Alpha, .Nu, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Omega, .Delta, .Epsilon],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Xi, .Omega, .Mu, .Alpha, .Iota]
  ]
theorem v1_166_pair : verseCount .Greek v1_166 = 88 ∧ verseTotal .Greek v1_166 = 10939 := ⟨rfl, rfl⟩

/-- Mark 14:33 (Pym 85, 6028). -/
def v1_167 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Epsilon, .Kappa, .Theta, .Alpha, .Mu, .Beta, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Delta, .Eta, .Mu, .Omicron, .Nu, .Epsilon, .Iota, .Nu]
  ]
theorem v1_167_pair : verseCount .Greek v1_167 = 85 ∧ verseTotal .Greek v1_167 = 6028 := ⟨rfl, rfl⟩

/-- Mark 14:34 (Pym 69, 8522). -/
def v1_168 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Lambda, .Upsilon, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Psi, .Upsilon, .Chi, .Eta],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Iota, .Nu, .Alpha, .Tau, .Epsilon],
    [.Omega, .Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Rho, .Eta, .Gamma, .Omicron, .Rho, .Epsilon, .Iota, .Tau, .Epsilon]
  ]
theorem v1_168_pair : verseCount .Greek v1_168 = 69 ∧ verseTotal .Greek v1_168 = 8522 := ⟨rfl, rfl⟩

/-- Mark 14:35 (Pym 81, 8583). -/
def v1_169 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Pi, .Tau, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Upsilon, .Chi, .Epsilon, .Tau, .Omicron],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Theta, .Eta],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta],
    [.Omega, .Rho, .Alpha]
  ]
theorem v1_169_pair : verseCount .Greek v1_169 = 81 ∧ verseTotal .Greek v1_169 = 8583 := ⟨rfl, rfl⟩

/-- Mark 14:36 (Pym 85, 8690). -/
def v1_170 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Beta, .Beta, .Alpha],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha],
    [.Sigma, .Omicron, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Nu, .Epsilon, .Gamma, .Kappa, .Epsilon],
    [.Tau, .Omicron],
    [.Pi, .Omicron, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Alpha, .Pi],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon],
    [.Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Iota],
    [.Sigma, .Upsilon]
  ]
theorem v1_170_pair : verseCount .Greek v1_170 = 85 ∧ verseTotal .Greek v1_170 = 8690 := ⟨rfl, rfl⟩

/-- Mark 14:37 (Pym 95, 12143). -/
def v1_171 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Iota, .Sigma, .Kappa, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Upsilon, .Delta, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Pi, .Epsilon, .Tau, .Rho, .Omega],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Iota, .Sigma, .Chi, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Mu, .Iota, .Alpha, .Nu],
    [.Omega, .Rho, .Alpha, .Nu],
    [.Gamma, .Rho, .Eta, .Gamma, .Omicron, .Rho, .Eta, .Sigma, .Alpha, .Iota]
  ]
theorem v1_171_pair : verseCount .Greek v1_171 = 95 ∧ verseTotal .Greek v1_171 = 12143 := ⟨rfl, rfl⟩

/-- Mark 14:38 (Pym 80, 6257). -/
def v1_172 : VerseOf .Greek := [
    [.Gamma, .Rho, .Eta, .Gamma, .Omicron, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Epsilon, .Lambda, .Theta, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Mu, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Pi, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Omicron, .Nu],
    [.Eta],
    [.Delta, .Epsilon],
    [.Sigma, .Alpha, .Rho, .Xi],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Eta, .SigmaFinal]
  ]
theorem v1_172_pair : verseCount .Greek v1_172 = 80 ∧ verseTotal .Greek v1_172 = 6257 := ⟨rfl, rfl⟩

/-- Mark 14:39 (Pym 43, 4875). -/
def v1_173 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Upsilon, .Xi, .Alpha, .Tau, .Omicron],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Omega, .Nu]
  ]
theorem v1_173_pair : verseCount .Greek v1_173 = 43 ∧ verseTotal .Greek v1_173 = 4875 := ⟨rfl, rfl⟩

/-- Mark 14:40 (Pym 102, 11891). -/
def v1_174 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Upsilon, .Delta, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Iota],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Rho, .Upsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Delta, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Tau, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v1_174_pair : verseCount .Greek v1_174 = 102 ∧ verseTotal .Greek v1_174 = 11891 := ⟨rfl, rfl⟩

/-- Mark 14:41 (Pym 132, 16240). -/
def v1_175 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Upsilon, .Delta, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Pi, .Alpha, .Upsilon, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Chi, .Epsilon, .Iota],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Eta],
    [.Omega, .Rho, .Alpha],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Iota, .Delta, .Omicron, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omega, .Nu]
  ]
theorem v1_175_pair : verseCount .Greek v1_175 = 132 ∧ verseTotal .Greek v1_175 = 16240 := ⟨rfl, rfl⟩

/-- Mark 14:42 (Pym 39, 2809). -/
def v1_176 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Gamma, .Omega, .Mu, .Epsilon, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Omicron],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Iota, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Eta, .Gamma, .Gamma, .Iota, .Kappa, .Epsilon, .Nu]
  ]
theorem v1_176_pair : verseCount .Greek v1_176 = 39 ∧ verseTotal .Greek v1_176 = 2809 := ⟨rfl, rfl⟩

/-- Mark 14:43 (Pym 139, 21710). -/
def v1_177 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Epsilon, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Mu, .Alpha, .Chi, .Alpha, .Iota, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Xi, .Upsilon, .Lambda, .Omega, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omega, .Nu]
  ]
theorem v1_177_pair : verseCount .Greek v1_177 = 139 ∧ verseTotal .Greek v1_177 = 21710 := ⟨rfl, rfl⟩

/-- Mark 14:44 (Pym 95, 12824). -/
def v1_178 : VerseOf .Greek := [
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Iota, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Sigma, .Sigma, .Eta, .Mu, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Omicron, .Nu],
    [.Alpha, .Nu],
    [.Phi, .Iota, .Lambda, .Eta, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Rho, .Alpha, .Tau, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Alpha, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Sigma, .Phi, .Alpha, .Lambda, .Omega, .SigmaFinal]
  ]
theorem v1_178_pair : verseCount .Greek v1_178 = 95 ∧ verseTotal .Greek v1_178 = 12824 := ⟨rfl, rfl⟩

/-- Mark 14:45 (Pym 55, 6933). -/
def v1_179 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Rho, .Alpha, .Beta, .Beta, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Phi, .Iota, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_179_pair : verseCount .Greek v1_179 = 55 ∧ verseTotal .Greek v1_179 = 6933 := ⟨rfl, rfl⟩

/-- Mark 14:46 (Pym 42, 4718). -/
def v1_180 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Epsilon, .Beta, .Alpha, .Lambda, .Alpha, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_180_pair : verseCount .Greek v1_180 = 42 ∧ verseTotal .Greek v1_180 = 4718 := ⟨rfl, rfl⟩

/-- Mark 14:47 (Pym 96, 13316). -/
def v1_181 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Omicron, .Tau, .Omega, .Nu],
    [.Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Mu, .Alpha, .Chi, .Alpha, .Iota, .Rho, .Alpha, .Nu],
    [.Epsilon, .Pi, .Alpha, .Iota, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Omega, .Tau, .Alpha, .Rho, .Iota, .Omicron, .Nu]
  ]
theorem v1_181_pair : verseCount .Greek v1_181 = 96 ∧ verseTotal .Greek v1_181 = 13316 := ⟨rfl, rfl⟩

/-- Mark 14:48 (Pym 81, 8826). -/
def v1_182 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Lambda, .Eta, .Sigma, .Tau, .Eta, .Nu],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Alpha, .Tau, .Epsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Mu, .Alpha, .Chi, .Alpha, .Iota, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Xi, .Upsilon, .Lambda, .Omega, .Nu],
    [.Sigma, .Upsilon, .Lambda, .Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Nu],
    [.Mu, .Epsilon]
  ]
theorem v1_182_pair : verseCount .Greek v1_182 = 81 ∧ verseTotal .Greek v1_182 = 8826 := ⟨rfl, rfl⟩

/-- Mark 14:49 (Pym 79, 8931). -/
def v1_183 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Eta, .Mu, .Eta, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Tau, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Mu, .Epsilon],
    [.Alpha, .Lambda, .Lambda],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Iota],
    [.Gamma, .Rho, .Alpha, .Phi, .Alpha, .Iota]
  ]
theorem v1_183_pair : verseCount .Greek v1_183 = 79 ∧ verseTotal .Greek v1_183 = 8931 := ⟨rfl, rfl⟩

/-- Mark 14:50 (Pym 27, 3577). -/
def v1_184 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Phi, .Upsilon, .Gamma, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v1_184_pair : verseCount .Greek v1_184 = 27 ∧ verseTotal .Greek v1_184 = 3577 := ⟨rfl, rfl⟩

/-- Mark 14:51 (Pym 78, 7973). -/
def v1_185 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Epsilon, .Alpha, .Nu, .Iota, .Sigma, .Kappa, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Epsilon, .Rho, .Iota, .Beta, .Epsilon, .Beta, .Lambda, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Sigma, .Iota, .Nu, .Delta, .Omicron, .Nu, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Gamma, .Upsilon, .Mu, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Rho, .Alpha, .Tau, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_185_pair : verseCount .Greek v1_185 = 78 ∧ verseTotal .Greek v1_185 = 7973 := ⟨rfl, rfl⟩

/-- Mark 14:52 (Pym 34, 3840). -/
def v1_186 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Iota, .Pi, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Iota, .Nu, .Delta, .Omicron, .Nu, .Alpha],
    [.Gamma, .Upsilon, .Mu, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Phi, .Upsilon, .Gamma, .Epsilon, .Nu]
  ]
theorem v1_186_pair : verseCount .Greek v1_186 = 34 ∧ verseTotal .Greek v1_186 = 3840 := ⟨rfl, rfl⟩

/-- Mark 14:53 (Pym 97, 8855). -/
def v1_187 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v1_187_pair : verseCount .Greek v1_187 = 97 ∧ verseTotal .Greek v1_187 = 8855 := ⟨rfl, rfl⟩

/-- Mark 14:54 (Pym 122, 16671). -/
def v1_188 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Epsilon, .Nu],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Upsilon, .Lambda, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Pi, .Eta, .Rho, .Epsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Rho, .Mu, .Alpha, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Phi, .Omega, .SigmaFinal]
  ]
theorem v1_188_pair : verseCount .Greek v1_188 = 122 ∧ verseTotal .Greek v1_188 = 16671 := ⟨rfl, rfl⟩

/-- Mark 14:55 (Pym 92, 10989). -/
def v1_189 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Delta, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omega, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Chi],
    [.Eta, .Upsilon, .Rho, .Iota, .Sigma, .Kappa, .Omicron, .Nu]
  ]
theorem v1_189_pair : verseCount .Greek v1_189 = 92 ∧ verseTotal .Greek v1_189 = 10989 := ⟨rfl, rfl⟩

/-- Mark 14:56 (Pym 57, 6505). -/
def v1_190 : VerseOf .Greek := [
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Sigma, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v1_190_pair : verseCount .Greek v1_190 = 57 ∧ verseTotal .Greek v1_190 = 6505 := ⟨rfl, rfl⟩

/-- Mark 14:57 (Pym 49, 6504). -/
def v1_191 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v1_191_pair : verseCount .Greek v1_191 = 49 ∧ verseTotal .Greek v1_191 = 6504 := ⟨rfl, rfl⟩

/-- Mark 14:58 (Pym 117, 15006). -/
def v1_192 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Upsilon, .Sigma, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Alpha, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .Pi, .Omicron, .Iota, .Eta, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Rho, .Iota, .Omega, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Alpha, .Chi, .Epsilon, .Iota, .Rho, .Omicron, .Pi, .Omicron, .Iota, .Eta, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Sigma, .Omega]
  ]
theorem v1_192_pair : verseCount .Greek v1_192 = 117 ∧ verseTotal .Greek v1_192 = 15006 := ⟨rfl, rfl⟩

/-- Mark 14:59 (Pym 31, 5067). -/
def v1_193 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Iota, .Sigma, .Eta],
    [.Eta, .Nu],
    [.Eta],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_193_pair : verseCount .Greek v1_193 = 31 ∧ verseTotal .Greek v1_193 = 5067 := ⟨rfl, rfl⟩

/-- Mark 14:60 (Pym 93, 11638). -/
def v1_194 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Nu],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Nu, .Eta],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v1_194_pair : verseCount .Greek v1_194 = 93 ∧ verseTotal .Greek v1_194 = 11638 := ⟨rfl, rfl⟩

/-- Mark 14:61 (Pym 98, 13195). -/
def v1_195 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Iota, .Omega, .Pi, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Nu, .Alpha, .Tau, .Omicron],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Omicron],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Sigma, .Upsilon],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_195_pair : verseCount .Greek v1_195 = 98 ∧ verseTotal .Greek v1_195 = 13195 := ⟨rfl, rfl⟩

/-- Mark 14:62 (Pym 112, 15273). -/
def v1_196 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Psi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Kappa],
    [.Delta, .Epsilon, .Xi, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Nu, .Epsilon, .Phi, .Epsilon, .Lambda, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon]
  ]
theorem v1_196_pair : verseCount .Greek v1_196 = 112 ∧ verseTotal .Greek v1_196 = 15273 := ⟨rfl, rfl⟩

/-- Mark 14:63 (Pym 67, 10091). -/
def v1_197 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Rho, .Rho, .Eta, .Xi, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Chi, .Iota, .Tau, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Iota],
    [.Epsilon, .Tau, .Iota],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omega, .Nu]
  ]
theorem v1_197_pair : verseCount .Greek v1_197 = 67 ∧ verseTotal .Greek v1_197 = 10091 := ⟨rfl, rfl⟩

/-- Mark 14:64 (Pym 78, 8046). -/
def v1_198 : VerseOf .Greek := [
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Phi, .Alpha, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Kappa, .Rho, .Iota, .Nu, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu, .Omicron, .Chi, .Omicron, .Nu],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_198_pair : verseCount .Greek v1_198 = 78 ∧ verseTotal .Greek v1_198 = 8046 := ⟨rfl, rfl⟩

/-- Mark 14:65 (Pym 134, 15348). -/
def v1_199 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Xi, .Alpha, .Nu, .Tau, .Omicron],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Mu, .Pi, .Tau, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Kappa, .Alpha, .Lambda, .Upsilon, .Pi, .Tau, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Omicron, .Lambda, .Alpha, .Phi, .Iota, .Zeta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Upsilon, .Pi, .Eta, .Rho, .Epsilon, .Tau, .Alpha, .Iota],
    [.Rho, .Alpha, .Pi, .Iota, .Sigma, .Mu, .Alpha, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu]
  ]
theorem v1_199_pair : verseCount .Greek v1_199 = 134 ∧ verseTotal .Greek v1_199 = 15348 := ⟨rfl, rfl⟩

/-- Mark 14:66 (Pym 63, 10357). -/
def v1_200 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Upsilon, .Lambda, .Eta],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Mu, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Sigma, .Kappa, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v1_200_pair : verseCount .Greek v1_200 = 63 ∧ verseTotal .Greek v1_200 = 10357 := ⟨rfl, rfl⟩

/-- Mark 14:67 (Pym 82, 8889). -/
def v1_201 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Theta, .Epsilon, .Rho, .Mu, .Alpha, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Mu, .Beta, .Lambda, .Epsilon, .Psi, .Alpha, .Sigma, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Alpha, .Zeta, .Alpha, .Rho, .Eta, .Nu, .Omicron, .Upsilon],
    [.Eta, .Sigma, .Theta, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v1_201_pair : verseCount .Greek v1_201 = 82 ∧ verseTotal .Greek v1_201 = 8889 := ⟨rfl, rfl⟩

/-- Mark 14:68 (Pym 92, 10513). -/
def v1_202 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Eta, .Rho, .Nu, .Eta, .Sigma, .Alpha, .Tau, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Alpha, .Mu, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Tau, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Xi, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Alpha, .Upsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Epsilon, .Kappa, .Tau, .Omega, .Rho],
    [.Epsilon, .Phi, .Omega, .Nu, .Eta, .Sigma, .Epsilon, .Nu]
  ]
theorem v1_202_pair : verseCount .Greek v1_202 = 92 ∧ verseTotal .Greek v1_202 = 10513 := ⟨rfl, rfl⟩

/-- Mark 14:69 (Pym 74, 8618). -/
def v1_203 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Sigma, .Kappa, .Eta],
    [.Iota, .Delta, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Omega, .Sigma, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v1_203_pair : verseCount .Greek v1_203 = 74 ∧ verseTotal .Greek v1_203 = 8618 := ⟨rfl, rfl⟩

/-- Mark 14:70 (Pym 110, 10428). -/
def v1_204 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Eta, .Rho, .Nu, .Epsilon, .Iota, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Omega, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Pi, .Epsilon, .Tau, .Rho, .Omega],
    [.Alpha, .Lambda, .Eta, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Lambda, .Alpha, .Lambda, .Iota, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .Mu, .Omicron, .Iota, .Alpha, .Zeta, .Epsilon, .Iota]
  ]
theorem v1_204_pair : verseCount .Greek v1_204 = 110 ∧ verseTotal .Greek v1_204 = 10428 := ⟨rfl, rfl⟩

/-- Mark 14:71 (Pym 67, 5952). -/
def v1_205 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Alpha, .Nu, .Alpha, .Theta, .Epsilon, .Mu, .Alpha, .Tau, .Iota, .Zeta, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Mu, .Nu, .Upsilon, .Nu, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Epsilon]
  ]
theorem v1_205_pair : verseCount .Greek v1_205 = 67 ∧ verseTotal .Greek v1_205 = 5952 := ⟨rfl, rfl⟩

/-- Mark 14:72 (Pym 133, 15746). -/
def v1_206 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Epsilon, .Kappa, .Tau, .Omega, .Rho],
    [.Epsilon, .Phi, .Omega, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Mu, .Nu, .Eta, .Sigma, .Theta, .Eta],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Rho, .Eta, .Mu, .Alpha],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Rho, .Iota, .Nu],
    [.Alpha, .Lambda, .Epsilon, .Kappa, .Tau, .Omicron, .Rho, .Alpha],
    [.Phi, .Omega, .Nu, .Eta, .Sigma, .Alpha, .Iota],
    [.Delta, .Iota, .SigmaFinal],
    [.Tau, .Rho, .Iota, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Alpha, .Pi, .Alpha, .Rho, .Nu, .Eta, .Sigma, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Beta, .Alpha, .Lambda, .Omega, .Nu],
    [.Epsilon, .Kappa, .Lambda, .Alpha, .Iota, .Epsilon, .Nu]
  ]
theorem v1_206_pair : verseCount .Greek v1_206 = 133 ∧ verseTotal .Greek v1_206 = 15746 := ⟨rfl, rfl⟩

/-- Mark 15:1 (Pym 136, 16218). -/
def v1_207 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omega, .Iota],
    [.Sigma, .Upsilon, .Mu, .Beta, .Omicron, .Upsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Delta, .Rho, .Iota, .Omicron, .Nu],
    [.Delta, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Pi, .Eta, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Alpha, .Nu],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omega]
  ]
theorem v1_207_pair : verseCount .Greek v1_207 = 136 ∧ verseTotal .Greek v1_207 = 16218 := ⟨rfl, rfl⟩

/-- Mark 15:2 (Pym 80, 10188). -/
def v1_208 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Upsilon],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Sigma, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v1_208_pair : verseCount .Greek v1_208 = 80 ∧ verseTotal .Greek v1_208 = 10188 := ⟨rfl, rfl⟩

/-- Mark 15:3 (Pym 34, 3546). -/
def v1_209 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Rho, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha]
  ]
theorem v1_209_pair : verseCount .Greek v1_209 = 34 ∧ verseTotal .Greek v1_209 = 3546 := ⟨rfl, rfl⟩

/-- Mark 15:4 (Pym 70, 7574). -/
def v1_210 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Nu, .Eta],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Iota, .Delta, .Epsilon],
    [.Pi, .Omicron, .Sigma, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v1_210_pair : verseCount .Greek v1_210 = 70 ∧ verseTotal .Greek v1_210 = 7574 := ⟨rfl, rfl⟩

/-- Mark 15:5 (Pym 51, 5323). -/
def v1_211 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Zeta, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .Nu]
  ]
theorem v1_211_pair : verseCount .Greek v1_211 = 51 ∧ verseTotal .Greek v1_211 = 5323 := ⟨rfl, rfl⟩

/-- Mark 15:6 (Pym 47, 4350). -/
def v1_212 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Omicron, .Rho, .Tau, .Eta, .Nu],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Upsilon, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu, .Alpha],
    [.Delta, .Epsilon, .Sigma, .Mu, .Iota, .Omicron, .Nu],
    [.Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Eta, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Omicron]
  ]
theorem v1_212_pair : verseCount .Greek v1_212 = 47 ∧ verseTotal .Greek v1_212 = 4350 := ⟨rfl, rfl⟩

/-- Mark 15:7 (Pym 82, 7863). -/
def v1_213 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Beta, .Alpha, .Rho, .Alpha, .Beta, .Beta, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Tau, .Alpha, .Sigma, .Iota, .Alpha, .Sigma, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon, .Delta, .Epsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Phi, .Omicron, .Nu, .Omicron, .Nu],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Eta, .Kappa, .Epsilon, .Iota, .Sigma, .Alpha, .Nu]
  ]
theorem v1_213_pair : verseCount .Greek v1_213 = 82 ∧ verseTotal .Greek v1_213 = 7863 := ⟨rfl, rfl⟩

/-- Mark 15:8 (Pym 47, 4602). -/
def v1_214 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Alpha, .Iota, .Tau, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_214_pair : verseCount .Greek v1_214 = 47 ∧ verseTotal .Greek v1_214 = 4602 := ⟨rfl, rfl⟩

/-- Mark 15:9 (Pym 67, 8471). -/
def v1_215 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu]
  ]
theorem v1_215_pair : verseCount .Greek v1_215 = 67 ∧ verseTotal .Greek v1_215 = 8471 := ⟨rfl, rfl⟩

/-- Mark 15:10 (Pym 54, 5604). -/
def v1_216 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Tau, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Phi, .Theta, .Omicron, .Nu, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v1_216_pair : verseCount .Greek v1_216 = 54 ∧ verseTotal .Greek v1_216 = 5604 := ⟨rfl, rfl⟩

/-- Mark 15:11 (Pym 63, 5513). -/
def v1_217 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Sigma, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Beta, .Alpha, .Rho, .Alpha, .Beta, .Beta, .Alpha, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_217_pair : verseCount .Greek v1_217 = 63 ∧ verseTotal .Greek v1_217 = 5513 := ⟨rfl, rfl⟩

/-- Mark 15:12 (Pym 83, 8509). -/
def v1_218 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Tau, .Epsilon],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega],
    [.Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu]
  ]
theorem v1_218_pair : verseCount .Greek v1_218 = 83 ∧ verseTotal .Greek v1_218 = 8509 := ⟨rfl, rfl⟩

/-- Mark 15:13 (Pym 30, 3439). -/
def v1_219 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Xi, .Alpha, .Nu],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Sigma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_219_pair : verseCount .Greek v1_219 = 30 ∧ verseTotal .Greek v1_219 = 3439 := ⟨rfl, rfl⟩

/-- Mark 15:14 (Pym 73, 7715). -/
def v1_220 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omega, .SigmaFinal],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Xi, .Alpha, .Nu],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Sigma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_220_pair : verseCount .Greek v1_220 = 73 ∧ verseTotal .Greek v1_220 = 7715 := ⟨rfl, rfl⟩

/-- Mark 15:15 (Pym 109, 13591). -/
def v1_221 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Omicron, .Chi, .Lambda, .Omega],
    [.Tau, .Omicron],
    [.Iota, .Kappa, .Alpha, .Nu, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Beta, .Alpha, .Rho, .Alpha, .Beta, .Beta, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Phi, .Rho, .Alpha, .Gamma, .Epsilon, .Lambda, .Lambda, .Omega, .Sigma, .Alpha, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Theta, .Eta]
  ]
theorem v1_221_pair : verseCount .Greek v1_221 = 109 ∧ verseTotal .Greek v1_221 = 13591 := ⟨rfl, rfl⟩

/-- Mark 15:16 (Pym 82, 9833). -/
def v1_222 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Iota, .Omega, .Tau, .Alpha, .Iota],
    [.Alpha, .Pi, .Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Lambda, .Eta, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Rho, .Alpha, .Iota, .Tau, .Omega, .Rho, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Alpha, .Nu]
  ]
theorem v1_222_pair : verseCount .Greek v1_222 = 82 ∧ verseTotal .Greek v1_222 = 9833 := ⟨rfl, rfl⟩

/-- Mark 15:17 (Pym 74, 8056). -/
def v1_223 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Delta, .Iota, .Delta, .Upsilon, .Sigma, .Kappa, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Rho, .Phi, .Upsilon, .Rho, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Iota, .Theta, .Epsilon, .Alpha, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Lambda, .Epsilon, .Xi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Kappa, .Alpha, .Nu, .Theta, .Iota, .Nu, .Omicron, .Nu],
    [.Sigma, .Tau, .Epsilon, .Phi, .Alpha, .Nu, .Omicron, .Nu]
  ]
theorem v1_223_pair : verseCount .Greek v1_223 = 74 ∧ verseTotal .Greek v1_223 = 8056 := ⟨rfl, rfl⟩

/-- Mark 15:18 (Pym 48, 5814). -/
def v1_224 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Xi, .Alpha, .Nu, .Tau, .Omicron],
    [.Alpha, .Sigma, .Pi, .Alpha, .Zeta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Chi, .Alpha, .Iota, .Rho, .Epsilon],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu]
  ]
theorem v1_224_pair : verseCount .Greek v1_224 = 48 ∧ verseTotal .Greek v1_224 = 5814 := ⟨rfl, rfl⟩

/-- Mark 15:19 (Pym 80, 11345). -/
def v1_225 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Upsilon, .Pi, .Tau, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .Nu],
    [.Kappa, .Alpha, .Lambda, .Alpha, .Mu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Epsilon, .Pi, .Tau, .Upsilon, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha],
    [.Gamma, .Omicron, .Nu, .Alpha, .Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Kappa, .Upsilon, .Nu, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v1_225_pair : verseCount .Greek v1_225 = 80 ∧ verseTotal .Greek v1_225 = 11345 := ⟨rfl, rfl⟩

/-- Mark 15:20 (Pym 109, 13524). -/
def v1_226 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Nu, .Epsilon, .Pi, .Alpha, .Iota, .Xi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Xi, .Epsilon, .Delta, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Rho, .Phi, .Upsilon, .Rho, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Epsilon, .Delta, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Alpha],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Alpha],
    [.Tau, .Alpha],
    [.Iota, .Delta, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Alpha, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_226_pair : verseCount .Greek v1_226 = 109 ∧ verseTotal .Greek v1_226 = 13524 := ⟨rfl, rfl⟩

/-- Mark 15:21 (Pym 108, 11777). -/
def v1_227 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Gamma, .Alpha, .Rho, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Omicron, .Nu, .Tau, .Alpha],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Alpha],
    [.Kappa, .Upsilon, .Rho, .Eta, .Nu, .Alpha, .Iota, .Omicron, .Nu],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Gamma, .Rho, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Alpha, .Lambda, .Epsilon, .Xi, .Alpha, .Nu, .Delta, .Rho, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Rho, .Omicron, .Upsilon, .Phi, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Rho, .Eta],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_227_pair : verseCount .Greek v1_227 = 108 ∧ verseTotal .Greek v1_227 = 11777 := ⟨rfl, rfl⟩

/-- Mark 15:22 (Pym 69, 6461). -/
def v1_228 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Gamma, .Omicron, .Lambda, .Gamma, .Omicron, .Theta, .Alpha, .Nu],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Epsilon, .Theta, .Epsilon, .Rho, .Mu, .Eta, .Nu, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Rho, .Alpha, .Nu, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Pi, .Omicron, .SigmaFinal]
  ]
theorem v1_228_pair : verseCount .Greek v1_228 = 69 ∧ verseTotal .Greek v1_228 = 6461 := ⟨rfl, rfl⟩

/-- Mark 15:23 (Pym 45, 4407). -/
def v1_229 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Iota, .Delta, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Sigma, .Mu, .Upsilon, .Rho, .Nu, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Omicron, .Iota, .Nu, .Omicron, .Nu],
    [.Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Nu]
  ]
theorem v1_229_pair : verseCount .Greek v1_229 = 45 ∧ verseTotal .Greek v1_229 = 4407 := ⟨rfl, rfl⟩

/-- Mark 15:24 (Pym 76, 7738). -/
def v1_230 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha, .Mu, .Epsilon, .Rho, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Tau, .Iota, .SigmaFinal],
    [.Tau, .Iota],
    [.Alpha, .Rho, .Eta]
  ]
theorem v1_230_pair : verseCount .Greek v1_230 = 76 ∧ verseTotal .Greek v1_230 = 7738 := ⟨rfl, rfl⟩

/-- Mark 15:25 (Pym 30, 4595). -/
def v1_231 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Omega, .Rho, .Alpha],
    [.Tau, .Rho, .Iota, .Tau, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_231_pair : verseCount .Greek v1_231 = 30 ∧ verseTotal .Greek v1_231 = 4595 := ⟨rfl, rfl⟩

/-- Mark 15:26 (Pym 61, 6768). -/
def v1_232 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Eta],
    [.Epsilon, .Pi, .Iota, .Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Iota, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Eta],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu]
  ]
theorem v1_232_pair : verseCount .Greek v1_232 = 61 ∧ verseTotal .Greek v1_232 = 6768 := ⟨rfl, rfl⟩

/-- Mark 15:27 (Pym 61, 10004). -/
def v1_233 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Delta, .Upsilon, .Omicron],
    [.Lambda, .Eta, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Alpha],
    [.Epsilon, .Kappa],
    [.Delta, .Epsilon, .Xi, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Alpha],
    [.Epsilon, .Xi],
    [.Epsilon, .Upsilon, .Omega, .Nu, .Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_233_pair : verseCount .Greek v1_233 = 61 ∧ verseTotal .Greek v1_233 = 10004 := ⟨rfl, rfl⟩

/-- Mark 15:29 (Pym 117, 12916). -/
def v1_234 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Iota, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Alpha],
    [.Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Upsilon, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Alpha, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Rho, .Iota, .Sigma, .Iota, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v1_234_pair : verseCount .Greek v1_234 = 117 ∧ verseTotal .Greek v1_234 = 12916 := ⟨rfl, rfl⟩

/-- Mark 15:30 (Pym 32, 5263). -/
def v1_235 : VerseOf .Greek := [
    [.Sigma, .Omega, .Sigma, .Omicron, .Nu],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omicron, .Upsilon]
  ]
theorem v1_235_pair : verseCount .Greek v1_235 = 32 ∧ verseTotal .Greek v1_235 = 5263 := ⟨rfl, rfl⟩

/-- Mark 15:31 (Pym 98, 12582). -/
def v1_236 : VerseOf .Greek := [
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Pi, .Alpha, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Omega, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Omega, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Sigma, .Omega, .Sigma, .Alpha, .Iota]
  ]
theorem v1_236_pair : verseCount .Greek v1_236 = 98 ∧ verseTotal .Greek v1_236 = 12582 := ⟨rfl, rfl⟩

/-- Mark 15:32 (Pym 111, 16945). -/
def v1_237 : VerseOf .Greek := [
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Tau, .Omega],
    [.Nu, .Upsilon, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Iota, .Delta, .Omega, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omega, .Nu, .Epsilon, .Iota, .Delta, .Iota, .Zeta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_237_pair : verseCount .Greek v1_237 = 111 ∧ verseTotal .Greek v1_237 = 16945 := ⟨rfl, rfl⟩

/-- Mark 15:33 (Pym 59, 7146). -/
def v1_238 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Omega, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Tau, .Eta, .SigmaFinal],
    [.Sigma, .Kappa, .Omicron, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Phi],
    [.Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Omega, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Alpha, .Tau, .Eta, .SigmaFinal]
  ]
theorem v1_238_pair : verseCount .Greek v1_238 = 59 ∧ verseTotal .Greek v1_238 = 7146 := ⟨rfl, rfl⟩

/-- Mark 15:34 (Pym 114, 11526). -/
def v1_239 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Epsilon, .Nu, .Alpha, .Tau, .Eta],
    [.Omega, .Rho, .Alpha],
    [.Epsilon, .Beta, .Omicron, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Epsilon, .Lambda, .Omega, .Iota],
    [.Epsilon, .Lambda, .Omega, .Iota],
    [.Lambda, .Epsilon, .Mu, .Alpha],
    [.Sigma, .Alpha, .Beta, .Alpha, .Chi, .Theta, .Alpha, .Nu, .Iota],
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Epsilon, .Theta, .Epsilon, .Rho, .Mu, .Eta, .Nu, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Iota],
    [.Epsilon, .Gamma, .Kappa, .Alpha, .Tau, .Epsilon, .Lambda, .Iota, .Pi, .Epsilon, .SigmaFinal],
    [.Mu, .Epsilon]
  ]
theorem v1_239_pair : verseCount .Greek v1_239 = 114 ∧ verseTotal .Greek v1_239 = 11526 := ⟨rfl, rfl⟩

/-- Mark 15:35 (Pym 52, 6573). -/
def v1_240 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Omicron, .Tau, .Omega, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Iota, .Delta, .Epsilon],
    [.Eta, .Lambda, .Iota, .Alpha, .Nu],
    [.Phi, .Omega, .Nu, .Epsilon, .Iota]
  ]
theorem v1_240_pair : verseCount .Greek v1_240 = 52 ∧ verseTotal .Greek v1_240 = 6573 := ⟨rfl, rfl⟩

/-- Mark 15:36 (Pym 103, 10783). -/
def v1_241 : VerseOf .Greek := [
    [.Delta, .Rho, .Alpha, .Mu, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Mu, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Sigma, .Pi, .Omicron, .Gamma, .Gamma, .Omicron, .Nu],
    [.Omicron, .Xi, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Alpha, .Mu, .Omega],
    [.Epsilon, .Pi, .Omicron, .Tau, .Iota, .Zeta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Alpha, .Phi, .Epsilon, .Tau, .Epsilon],
    [.Iota, .Delta, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Eta, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Lambda, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_241_pair : verseCount .Greek v1_241 = 103 ∧ verseTotal .Greek v1_241 = 10783 := ⟨rfl, rfl⟩

/-- Mark 15:37 (Pym 36, 4088). -/
def v1_242 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Phi, .Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Pi, .Nu, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu]
  ]
theorem v1_242_pair : verseCount .Greek v1_242 = 36 ∧ verseTotal .Greek v1_242 = 4088 := ⟨rfl, rfl⟩

/-- Mark 15:38 (Pym 51, 7484). -/
def v1_243 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Pi, .Epsilon, .Tau, .Alpha, .Sigma, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Alpha, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Chi, .Iota, .Sigma, .Theta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Upsilon, .Omicron],
    [.Alpha, .Pi],
    [.Alpha, .Nu, .Omega, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Omega]
  ]
theorem v1_243_pair : verseCount .Greek v1_243 = 51 ∧ verseTotal .Greek v1_243 = 7484 := ⟨rfl, rfl⟩

/-- Mark 15:39 (Pym 95, 14165). -/
def v1_244 : VerseOf .Greek := [
    [.Iota, .Delta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Kappa, .Epsilon, .Nu, .Tau, .Upsilon, .Rho, .Iota, .Omega, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Omega, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Epsilon, .Nu, .Alpha, .Nu, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Pi, .Nu, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Eta, .Nu]
  ]
theorem v1_244_pair : verseCount .Greek v1_244 = 95 ∧ verseTotal .Greek v1_244 = 14165 := ⟨rfl, rfl⟩

/-- Mark 15:40 (Pym 109, 9720). -/
def v1_245 : VerseOf .Greek := [
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Epsilon, .Nu],
    [.Theta, .Epsilon, .Omega, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha],
    [.Eta],
    [.Mu, .Alpha, .Gamma, .Delta, .Alpha, .Lambda, .Eta, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha],
    [.Eta],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Sigma, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Alpha, .Lambda, .Omega, .Mu, .Eta]
  ]
theorem v1_245_pair : verseCount .Greek v1_245 = 109 ∧ verseTotal .Greek v1_245 = 9720 := ⟨rfl, rfl⟩

/-- Mark 15:41 (Pym 93, 9628). -/
def v1_246 : VerseOf .Greek := [
    [.Alpha, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Eta, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Eta, .Kappa, .Omicron, .Nu, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Nu, .Alpha, .Beta, .Alpha, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha]
  ]
theorem v1_246_pair : verseCount .Greek v1_246 = 93 ∧ verseTotal .Greek v1_246 = 9628 := ⟨rfl, rfl⟩

/-- Mark 15:42 (Pym 52, 3947). -/
def v1_247 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Delta, .Eta],
    [.Omicron, .Psi, .Iota, .Alpha, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Iota],
    [.Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Sigma, .Kappa, .Epsilon, .Upsilon, .Eta],
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omicron, .Nu]
  ]
theorem v1_247_pair : verseCount .Greek v1_247 = 52 ∧ verseTotal .Greek v1_247 = 3947 := ⟨rfl, rfl⟩

/-- Mark 15:43 (Pym 139, 17633). -/
def v1_248 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Iota, .Omega, .Sigma, .Eta, .Phi],
    [.Omicron],
    [.Alpha, .Pi, .Omicron],
    [.Alpha, .Rho, .Iota, .Mu, .Alpha, .Theta, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Upsilon, .Sigma, .Chi, .Eta, .Mu, .Omega, .Nu],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Lambda, .Mu, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Tau, .Eta, .Sigma, .Alpha, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v1_248_pair : verseCount .Greek v1_248 = 139 ∧ verseTotal .Greek v1_248 = 17633 := ⟨rfl, rfl⟩

/-- Mark 15:44 (Pym 93, 7937). -/
def v1_249 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota],
    [.Eta, .Delta, .Eta],
    [.Tau, .Epsilon, .Theta, .Nu, .Eta, .Kappa, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Epsilon, .Nu, .Tau, .Upsilon, .Rho, .Iota, .Omega, .Nu, .Alpha],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota],
    [.Pi, .Alpha, .Lambda, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Nu]
  ]
theorem v1_249_pair : verseCount .Greek v1_249 = 93 ∧ verseTotal .Greek v1_249 = 7937 := ⟨rfl, rfl⟩

/-- Mark 15:45 (Pym 48, 9377). -/
def v1_250 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Epsilon, .Nu, .Tau, .Upsilon, .Rho, .Iota, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Delta, .Omega, .Rho, .Eta, .Sigma, .Alpha, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Pi, .Tau, .Omega, .Mu, .Alpha],
    [.Tau, .Omega],
    [.Iota, .Omega, .Sigma, .Eta, .Phi]
  ]
theorem v1_250_pair : verseCount .Greek v1_250 = 48 ∧ verseTotal .Greek v1_250 = 9377 := ⟨rfl, rfl⟩

/-- Mark 15:46 (Pym 137, 11064). -/
def v1_251 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha, .Sigma, .Alpha, .SigmaFinal],
    [.Sigma, .Iota, .Nu, .Delta, .Omicron, .Nu, .Alpha],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Lambda, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu, .Epsilon, .Iota, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Iota, .Nu, .Delta, .Omicron, .Nu, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Eta, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omega],
    [.Omicron],
    [.Eta, .Nu],
    [.Lambda, .Epsilon, .Lambda, .Alpha, .Tau, .Omicron, .Mu, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Pi, .Epsilon, .Tau, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Kappa, .Upsilon, .Lambda, .Iota, .Sigma, .Epsilon, .Nu],
    [.Lambda, .Iota, .Theta, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Theta, .Upsilon, .Rho, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Upsilon]
  ]
theorem v1_251_pair : verseCount .Greek v1_251 = 137 ∧ verseTotal .Greek v1_251 = 11064 := ⟨rfl, rfl⟩

/-- Mark 15:47 (Pym 53, 4730). -/
def v1_252 : VerseOf .Greek := [
    [.Eta],
    [.Delta, .Epsilon],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha],
    [.Eta],
    [.Mu, .Alpha, .Gamma, .Delta, .Alpha, .Lambda, .Eta, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha],
    [.Eta],
    [.Iota, .Omega, .Sigma, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Theta, .Epsilon, .Omega, .Rho, .Omicron, .Upsilon, .Nu],
    [.Pi, .Omicron, .Upsilon],
    [.Tau, .Epsilon, .Theta, .Epsilon, .Iota, .Tau, .Alpha, .Iota]
  ]
theorem v1_252_pair : verseCount .Greek v1_252 = 53 ∧ verseTotal .Greek v1_252 = 4730 := ⟨rfl, rfl⟩

/-- Mark 16:1 (Pym 109, 11253). -/
def v1_253 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha],
    [.Eta],
    [.Mu, .Alpha, .Gamma, .Delta, .Alpha, .Lambda, .Eta, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha],
    [.Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Alpha, .Lambda, .Omega, .Mu, .Eta],
    [.Eta, .Gamma, .Omicron, .Rho, .Alpha, .Sigma, .Alpha, .Nu],
    [.Alpha, .Rho, .Omega, .Mu, .Alpha, .Tau, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Alpha, .Lambda, .Epsilon, .Iota, .Psi, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_253_pair : verseCount .Greek v1_253 = 109 ∧ verseTotal .Greek v1_253 = 11253 := ⟨rfl, rfl⟩

/-- Mark 16:2 (Pym 68, 8157). -/
def v1_254 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Iota, .Alpha, .Nu],
    [.Pi, .Rho, .Omega, .Iota],
    [.Tau, .Eta],
    [.Mu, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omega, .Nu],
    [.Epsilon, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Alpha, .Nu, .Alpha, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Eta, .Lambda, .Iota, .Omicron, .Upsilon]
  ]
theorem v1_254_pair : verseCount .Greek v1_254 = 68 ∧ verseTotal .Greek v1_254 = 8157 := ⟨rfl, rfl⟩

/-- Mark 16:3 (Pym 65, 6220). -/
def v1_255 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Kappa, .Upsilon, .Lambda, .Iota, .Sigma, .Epsilon, .Iota],
    [.Eta, .Mu, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Iota, .Theta, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Upsilon, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Upsilon]
  ]
theorem v1_255_pair : verseCount .Greek v1_255 = 65 ∧ verseTotal .Greek v1_255 = 6220 := ⟨rfl, rfl⟩

/-- Mark 16:4 (Pym 61, 5878). -/
def v1_256 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Beta, .Lambda, .Epsilon, .Psi, .Alpha, .Sigma, .Alpha, .Iota],
    [.Theta, .Epsilon, .Omega, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Epsilon, .Kappa, .Upsilon, .Lambda, .Iota, .Sigma, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Lambda, .Iota, .Theta, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Epsilon, .Gamma, .Alpha, .SigmaFinal],
    [.Sigma, .Phi, .Omicron, .Delta, .Rho, .Alpha]
  ]
theorem v1_256_pair : verseCount .Greek v1_256 = 61 ∧ verseTotal .Greek v1_256 = 5878 := ⟨rfl, rfl⟩

/-- Mark 16:5 (Pym 105, 5728). -/
def v1_257 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Nu, .Epsilon, .Alpha, .Nu, .Iota, .Sigma, .Kappa, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon, .Xi, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Beta, .Epsilon, .Beta, .Lambda, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Sigma, .Tau, .Omicron, .Lambda, .Eta, .Nu],
    [.Lambda, .Epsilon, .Upsilon, .Kappa, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Theta, .Alpha, .Mu, .Beta, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v1_257_pair : verseCount .Greek v1_257 = 105 ∧ verseTotal .Greek v1_257 = 5728 := ⟨rfl, rfl⟩

/-- Mark 16:6 (Pym 108, 10309). -/
def v1_258 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Mu, .Eta],
    [.Epsilon, .Kappa, .Theta, .Alpha, .Mu, .Beta, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Alpha, .Zeta, .Alpha, .Rho, .Eta, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Eta, .Gamma, .Epsilon, .Rho, .Theta, .Eta],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omega, .Delta, .Epsilon],
    [.Iota, .Delta, .Epsilon],
    [.Omicron],
    [.Tau, .Omicron, .Pi, .Omicron, .SigmaFinal],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Theta, .Eta, .Kappa, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_258_pair : verseCount .Greek v1_258 = 108 ∧ verseTotal .Greek v1_258 = 10309 := ⟨rfl, rfl⟩

/-- Mark 16:7 (Pym 102, 11522). -/
def v1_259 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Pi, .Epsilon, .Tau, .Rho, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Rho, .Omicron, .Alpha, .Gamma, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Psi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v1_259_pair : verseCount .Greek v1_259 = 102 ∧ verseTotal .Greek v1_259 = 11522 := ⟨rfl, rfl⟩

/-- Mark 16:8 (Pym 266, 29336) — word-decomposed (long verse). -/
def v1_260_w0 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v1_260_w1 : WordOf .Greek := [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota]
def v1_260_w2 : WordOf .Greek := [.Epsilon, .Phi, .Upsilon, .Gamma, .Omicron, .Nu]
def v1_260_w3 : WordOf .Greek := [.Alpha, .Pi, .Omicron]
def v1_260_w4 : WordOf .Greek := [.Tau, .Omicron, .Upsilon]
def v1_260_w5 : WordOf .Greek := [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Upsilon]
def v1_260_w6 : WordOf .Greek := [.Epsilon, .Iota, .Chi, .Epsilon, .Nu]
def v1_260_w7 : WordOf .Greek := [.Gamma, .Alpha, .Rho]
def v1_260_w8 : WordOf .Greek := [.Alpha, .Upsilon, .Tau, .Alpha, .SigmaFinal]
def v1_260_w9 : WordOf .Greek := [.Tau, .Rho, .Omicron, .Mu, .Omicron, .SigmaFinal]
def v1_260_w10 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v1_260_w11 : WordOf .Greek := [.Epsilon, .Kappa, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .SigmaFinal]
def v1_260_w12 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v1_260_w13 : WordOf .Greek := [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Iota]
def v1_260_w14 : WordOf .Greek := [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu]
def v1_260_w15 : WordOf .Greek := [.Epsilon, .Iota, .Pi, .Alpha, .Nu]
def v1_260_w16 : WordOf .Greek := [.Epsilon, .Phi, .Omicron, .Beta, .Omicron, .Upsilon, .Nu, .Tau, .Omicron]
def v1_260_w17 : WordOf .Greek := [.Gamma, .Alpha, .Rho]
def v1_260_w18 : WordOf .Greek := [.Pi, .Alpha, .Nu, .Tau, .Alpha]
def v1_260_w19 : WordOf .Greek := [.Delta, .Epsilon]
def v1_260_w20 : WordOf .Greek := [.Tau, .Alpha]
def v1_260_w21 : WordOf .Greek := [.Pi, .Alpha, .Rho, .Eta, .Gamma, .Gamma, .Epsilon, .Lambda, .Mu, .Epsilon, .Nu, .Alpha]
def v1_260_w22 : WordOf .Greek := [.Tau, .Omicron, .Iota, .SigmaFinal]
def v1_260_w23 : WordOf .Greek := [.Pi, .Epsilon, .Rho, .Iota]
def v1_260_w24 : WordOf .Greek := [.Tau, .Omicron, .Nu]
def v1_260_w25 : WordOf .Greek := [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Nu]
def v1_260_w26 : WordOf .Greek := [.Sigma, .Upsilon, .Nu, .Tau, .Omicron, .Mu, .Omega, .SigmaFinal]
def v1_260_w27 : WordOf .Greek := [.Epsilon, .Xi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Nu]
def v1_260_w28 : WordOf .Greek := [.Mu, .Epsilon, .Tau, .Alpha]
def v1_260_w29 : WordOf .Greek := [.Delta, .Epsilon]
def v1_260_w30 : WordOf .Greek := [.Tau, .Alpha, .Upsilon, .Tau, .Alpha]
def v1_260_w31 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v1_260_w32 : WordOf .Greek := [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal]
def v1_260_w33 : WordOf .Greek := [.Omicron]
def v1_260_w34 : WordOf .Greek := [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal]
def v1_260_w35 : WordOf .Greek := [.Alpha, .Pi, .Omicron]
def v1_260_w36 : WordOf .Greek := [.Alpha, .Nu, .Alpha, .Tau, .Omicron, .Lambda, .Eta, .SigmaFinal]
def v1_260_w37 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v1_260_w38 : WordOf .Greek := [.Alpha, .Chi, .Rho, .Iota]
def v1_260_w39 : WordOf .Greek := [.Delta, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal]
def v1_260_w40 : WordOf .Greek := [.Epsilon, .Xi, .Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu]
def v1_260_w41 : WordOf .Greek := [.Delta, .Iota]
def v1_260_w42 : WordOf .Greek := [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
def v1_260_w43 : WordOf .Greek := [.Tau, .Omicron]
def v1_260_w44 : WordOf .Greek := [.Iota, .Epsilon, .Rho, .Omicron, .Nu]
def v1_260_w45 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v1_260_w46 : WordOf .Greek := [.Alpha, .Phi, .Theta, .Alpha, .Rho, .Tau, .Omicron, .Nu]
def v1_260_w47 : WordOf .Greek := [.Kappa, .Eta, .Rho, .Upsilon, .Gamma, .Mu, .Alpha]
def v1_260_w48 : WordOf .Greek := [.Tau, .Eta, .SigmaFinal]
def v1_260_w49 : WordOf .Greek := [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Upsilon]
def v1_260_w50 : WordOf .Greek := [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .SigmaFinal]
def v1_260_w51 : WordOf .Greek := [.Alpha, .Mu, .Eta, .Nu]
def v1_260 : VerseOf .Greek := [v1_260_w0, v1_260_w1, v1_260_w2, v1_260_w3, v1_260_w4, v1_260_w5, v1_260_w6, v1_260_w7, v1_260_w8, v1_260_w9, v1_260_w10, v1_260_w11, v1_260_w12, v1_260_w13, v1_260_w14, v1_260_w15, v1_260_w16, v1_260_w17, v1_260_w18, v1_260_w19, v1_260_w20, v1_260_w21, v1_260_w22, v1_260_w23, v1_260_w24, v1_260_w25, v1_260_w26, v1_260_w27, v1_260_w28, v1_260_w29, v1_260_w30, v1_260_w31, v1_260_w32, v1_260_w33, v1_260_w34, v1_260_w35, v1_260_w36, v1_260_w37, v1_260_w38, v1_260_w39, v1_260_w40, v1_260_w41, v1_260_w42, v1_260_w43, v1_260_w44, v1_260_w45, v1_260_w46, v1_260_w47, v1_260_w48, v1_260_w49, v1_260_w50, v1_260_w51]
theorem v1_260_pair : verseCount .Greek v1_260 = 266 ∧ verseTotal .Greek v1_260 = 29336 := ⟨rfl, rfl⟩

/-- Mark 16:9 (Pym 80, 7653). -/
def v1_261 : VerseOf .Greek := [
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omega, .Iota],
    [.Pi, .Rho, .Omega, .Tau, .Eta],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Phi, .Alpha, .Nu, .Eta],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha],
    [.Tau, .Eta],
    [.Mu, .Alpha, .Gamma, .Delta, .Alpha, .Lambda, .Eta, .Nu, .Eta],
    [.Pi, .Alpha, .Rho],
    [.Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Beta, .Epsilon, .Beta, .Lambda, .Eta, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha]
  ]
theorem v1_261_pair : verseCount .Greek v1_261 = 80 ∧ verseTotal .Greek v1_261 = 7653 := ⟨rfl, rfl⟩

/-- Mark 16:10 (Pym 68, 5418). -/
def v1_262 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Epsilon, .Iota, .Sigma, .Alpha],
    [.Alpha, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Nu, .Theta, .Omicron, .Upsilon, .Sigma, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Lambda, .Alpha, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v1_262_pair : verseCount .Greek v1_262 = 68 ∧ verseTotal .Greek v1_262 = 5418 := ⟨rfl, rfl⟩

/-- Mark 16:11 (Pym 48, 4142). -/
def v1_263 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Zeta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Epsilon, .Alpha, .Theta, .Eta],
    [.Upsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Eta, .Pi, .Iota, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v1_263_pair : verseCount .Greek v1_263 = 48 ∧ verseTotal .Greek v1_263 = 4142 := ⟨rfl, rfl⟩

/-- Mark 16:12 (Pym 76, 9144). -/
def v1_264 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Delta, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Alpha],
    [.Mu, .Omicron, .Rho, .Phi, .Eta],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Rho, .Omicron, .Nu]
  ]
theorem v1_264_pair : verseCount .Greek v1_264 = 76 ∧ verseTotal .Greek v1_264 = 9144 := ⟨rfl, rfl⟩

/-- Mark 16:13 (Pym 61, 4277). -/
def v1_265 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Iota],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu]
  ]
theorem v1_265_pair : verseCount .Greek v1_265 = 61 ∧ verseTotal .Greek v1_265 = 4277 := ⟨rfl, rfl⟩

/-- Mark 16:14 (Pym 137, 13543). -/
def v1_266 : VerseOf .Greek := [
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Nu, .Alpha, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Epsilon, .Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Nu, .Epsilon, .Iota, .Delta, .Iota, .Sigma, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Kappa, .Lambda, .Eta, .Rho, .Omicron, .Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Alpha, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Gamma, .Eta, .Gamma, .Epsilon, .Rho, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu]
  ]
theorem v1_266_pair : verseCount .Greek v1_266 = 137 ∧ verseTotal .Greek v1_266 = 13543 := ⟨rfl, rfl⟩

/-- Mark 16:15 (Pym 75, 6887). -/
def v1_267 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Alpha, .Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Eta, .Rho, .Upsilon, .Xi, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Tau, .Eta],
    [.Kappa, .Tau, .Iota, .Sigma, .Epsilon, .Iota]
  ]
theorem v1_267_pair : verseCount .Greek v1_267 = 75 ∧ verseTotal .Greek v1_267 = 6887 := ⟨rfl, rfl⟩

/-- Mark 16:16 (Pym 58, 5911). -/
def v1_268 : VerseOf .Greek := [
    [.Omicron],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Omega, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Rho, .Iota, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_268_pair : verseCount .Greek v1_268 = 58 ∧ verseTotal .Greek v1_268 = 5911 := ⟨rfl, rfl⟩

/-- Mark 16:17 (Pym 99, 10230). -/
def v1_269 : VerseOf .Greek := [
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha, .Iota, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota, .Nu, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v1_269_pair : verseCount .Greek v1_269 = 99 ∧ verseTotal .Greek v1_269 = 10230 := ⟨rfl, rfl⟩

/-- Mark 16:18 (Pym 91, 12309). -/
def v1_270 : VerseOf .Greek := [
    [.Omicron, .Phi, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Nu],
    [.Theta, .Alpha, .Nu, .Alpha, .Sigma, .Iota, .Mu, .Omicron, .Nu],
    [.Tau, .Iota],
    [.Pi, .Iota, .Omega, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Beta, .Lambda, .Alpha, .Psi, .Eta],
    [.Epsilon, .Pi, .Iota],
    [.Alpha, .Rho, .Rho, .Omega, .Sigma, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Theta, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v1_270_pair : verseCount .Greek v1_270 = 91 ∧ verseTotal .Greek v1_270 = 12309 := ⟨rfl, rfl⟩

/-- Mark 16:19 (Pym 86, 8916). -/
def v1_271 : VerseOf .Greek := [
    [.Omicron],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Lambda, .Eta, .Mu, .Phi, .Theta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Iota, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Delta, .Epsilon, .Xi, .Iota, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v1_271_pair : verseCount .Greek v1_271 = 86 ∧ verseTotal .Greek v1_271 = 8916 := ⟨rfl, rfl⟩

/-- Mark 16:20 (Pym 106, 13094). -/
def v1_272 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Eta, .Rho, .Upsilon, .Xi, .Alpha, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .Chi, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Rho, .Gamma, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Beta, .Epsilon, .Beta, .Alpha, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omega, .Nu]
  ]
theorem v1_272_pair : verseCount .Greek v1_272 = 106 ∧ verseTotal .Greek v1_272 = 13094 := ⟨rfl, rfl⟩
