/-!
# The Tapestry — NT 06-Ro, part 2 of 2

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


/-- Romans 15:28 (Pym 82, 9572). -/
def v1_0 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Pi, .Iota, .Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Delta, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Pi, .Alpha, .Nu, .Iota, .Alpha, .Nu]
  ]
theorem v1_0_pair : verseCount .Greek v1_0 = 82 ∧ verseTotal .Greek v1_0 = 9572 := ⟨rfl, rfl⟩

/-- Romans 15:29 (Pym 61, 7289). -/
def v1_1 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Delta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Iota, .Alpha, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Mu, .Alpha, .Iota]
  ]
theorem v1_1_pair : verseCount .Greek v1_1 = 61 ∧ verseTotal .Greek v1_1 = 7289 := ⟨rfl, rfl⟩

/-- Romans 15:30 (Pym 128, 16508). -/
def v1_2 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omega],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Nu, .Iota, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Alpha, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu]
  ]
theorem v1_2_pair : verseCount .Greek v1_2 = 128 ∧ verseTotal .Greek v1_2 = 16508 := ⟨rfl, rfl⟩

/-- Romans 15:31 (Pym 94, 10012). -/
def v1_3 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Rho, .Upsilon, .Sigma, .Theta, .Omega],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Epsilon, .Iota, .Theta, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Epsilon, .Upsilon, .Pi, .Rho, .Omicron, .Sigma, .Delta, .Epsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v1_3_pair : verseCount .Greek v1_3 = 94 ∧ verseTotal .Greek v1_3 = 10012 := ⟨rfl, rfl⟩

/-- Romans 15:32 (Pym 56, 6699). -/
def v1_4 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Chi, .Alpha, .Rho, .Alpha],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Nu, .Alpha, .Pi, .Alpha, .Upsilon, .Sigma, .Omega, .Mu, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v1_4_pair : verseCount .Greek v1_4 = 56 ∧ verseTotal .Greek v1_4 = 6699 := ⟨rfl, rfl⟩

/-- Romans 15:33 (Pym 35, 4268). -/
def v1_5 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Mu, .Eta, .Nu]
  ]
theorem v1_5_pair : verseCount .Greek v1_5 = 35 ∧ verseTotal .Greek v1_5 = 4268 := ⟨rfl, rfl⟩

/-- Romans 16:1 (Pym 77, 7757). -/
def v1_6 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Iota, .Sigma, .Tau, .Eta, .Mu, .Iota],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Phi, .Omicron, .Iota, .Beta, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Eta, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Epsilon, .Gamma, .Chi, .Rho, .Epsilon, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v1_6_pair : verseCount .Greek v1_6 = 77 ∧ verseTotal .Greek v1_6 = 7757 := ⟨rfl, rfl⟩

/-- Romans 16:2 (Pym 121, 16190). -/
def v1_7 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Epsilon, .Xi, .Eta, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Alpha, .Xi, .Iota, .Omega, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Sigma, .Tau, .Eta, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Nu],
    [.Omega],
    [.Alpha, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Chi, .Rho, .Eta, .Zeta, .Eta],
    [.Pi, .Rho, .Alpha, .Gamma, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Tau, .Alpha, .Tau, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_7_pair : verseCount .Greek v1_7 = 121 ∧ verseTotal .Greek v1_7 = 16190 := ⟨rfl, rfl⟩

/-- Romans 16:3 (Pym 54, 7352). -/
def v1_8 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Pi, .Rho, .Iota, .Sigma, .Kappa, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Upsilon, .Lambda, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Rho, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v1_8_pair : verseCount .Greek v1_8 = 54 ∧ verseTotal .Greek v1_8 = 7352 := ⟨rfl, rfl⟩

/-- Romans 16:4 (Pym 101, 15052). -/
def v1_9 : VerseOf .Greek := [
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Eta, .SigmaFinal],
    [.Psi, .Upsilon, .Chi, .Eta, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Rho, .Alpha, .Chi, .Eta, .Lambda, .Omicron, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Theta, .Eta, .Kappa, .Alpha, .Nu],
    [.Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Omega],
    [.Mu, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu]
  ]
theorem v1_9_pair : verseCount .Greek v1_9 = 101 ∧ verseTotal .Greek v1_9 = 15052 := ⟨rfl, rfl⟩

/-- Romans 16:5 (Pym 91, 9626). -/
def v1_10 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Tau],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Nu],
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Pi, .Alpha, .Iota, .Nu, .Epsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Pi, .Alpha, .Rho, .Chi, .Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu]
  ]
theorem v1_10_pair : verseCount .Greek v1_10 = 91 ∧ verseTotal .Greek v1_10 = 9626 := ⟨rfl, rfl⟩

/-- Romans 16:6 (Pym 40, 2915). -/
def v1_11 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .Mu],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Kappa, .Omicron, .Pi, .Iota, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v1_11_pair : verseCount .Greek v1_11 = 40 ∧ verseTotal .Greek v1_11 = 2915 := ⟨rfl, rfl⟩

/-- Romans 16:7 (Pym 128, 13875). -/
def v1_12 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Nu, .Delta, .Rho, .Omicron, .Nu, .Iota, .Kappa, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omicron, .Upsilon, .Nu, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Gamma, .Gamma, .Epsilon, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Iota, .Chi, .Mu, .Alpha, .Lambda, .Omega, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Eta, .Mu, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega]
  ]
theorem v1_12_pair : verseCount .Greek v1_12 = 128 ∧ verseTotal .Greek v1_12 = 13875 := ⟨rfl, rfl⟩

/-- Romans 16:8 (Pym 39, 4107). -/
def v1_13 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Mu, .Pi, .Lambda, .Iota, .Alpha, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega]
  ]
theorem v1_13_pair : verseCount .Greek v1_13 = 39 ∧ verseTotal .Greek v1_13 = 4107 := ⟨rfl, rfl⟩

/-- Romans 16:9 (Pym 63, 8726). -/
def v1_14 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Upsilon, .Rho, .Beta, .Alpha, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Alpha, .Chi, .Upsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v1_14_pair : verseCount .Greek v1_14 = 63 ∧ verseTotal .Greek v1_14 = 8726 := ⟨rfl, rfl⟩

/-- Romans 16:10 (Pym 64, 8145). -/
def v1_15 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Lambda, .Eta, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Beta, .Omicron, .Upsilon, .Lambda, .Omicron, .Upsilon]
  ]
theorem v1_15_pair : verseCount .Greek v1_15 = 64 ∧ verseTotal .Greek v1_15 = 8145 := ⟨rfl, rfl⟩

/-- Romans 16:11 (Pym 73, 10938). -/
def v1_16 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Eta, .Rho, .Omega, .Delta, .Iota, .Omega, .Nu, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Gamma, .Gamma, .Epsilon, .Nu, .Eta],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Nu, .Alpha, .Rho, .Kappa, .Iota, .Sigma, .Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega]
  ]
theorem v1_16_pair : verseCount .Greek v1_16 = 73 ∧ verseTotal .Greek v1_16 = 10938 := ⟨rfl, rfl⟩

/-- Romans 16:12 (Pym 99, 12219). -/
def v1_17 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Tau, .Rho, .Upsilon, .Phi, .Alpha, .Iota, .Nu, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Rho, .Upsilon, .Phi, .Omega, .Sigma, .Alpha, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Omicron, .Pi, .Iota, .Omega, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Pi, .Epsilon, .Rho, .Sigma, .Iota, .Delta, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Eta, .Nu],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Kappa, .Omicron, .Pi, .Iota, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega]
  ]
theorem v1_17_pair : verseCount .Greek v1_17 = 99 ∧ verseTotal .Greek v1_17 = 12219 := ⟨rfl, rfl⟩

/-- Romans 16:13 (Pym 57, 6752). -/
def v1_18 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Rho, .Omicron, .Upsilon, .Phi, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Kappa, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Omicron, .Upsilon]
  ]
theorem v1_18_pair : verseCount .Greek v1_18 = 57 ∧ verseTotal .Greek v1_18 = 6752 := ⟨rfl, rfl⟩

/-- Romans 16:14 (Pym 69, 7655). -/
def v1_19 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Sigma, .Upsilon, .Gamma, .Kappa, .Rho, .Iota, .Tau, .Omicron, .Nu],
    [.Phi, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Rho, .Mu, .Eta, .Nu],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .Beta, .Alpha, .Nu],
    [.Epsilon, .Rho, .Mu, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_19_pair : verseCount .Greek v1_19 = 69 ∧ verseTotal .Greek v1_19 = 7655 := ⟨rfl, rfl⟩

/-- Romans 16:15 (Pym 89, 9104). -/
def v1_20 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Phi, .Iota, .Lambda, .Omicron, .Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omicron, .Upsilon, .Lambda, .Iota, .Alpha, .Nu],
    [.Nu, .Eta, .Rho, .Epsilon, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Lambda, .Upsilon, .Mu, .Pi, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_20_pair : verseCount .Greek v1_20 = 89 ∧ verseTotal .Greek v1_20 = 9104 := ⟨rfl, rfl⟩

/-- Romans 16:16 (Pym 71, 7652). -/
def v1_21 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Phi, .Iota, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Gamma, .Iota, .Omega],
    [.Alpha, .Sigma, .Pi, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Iota],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_21_pair : verseCount .Greek v1_21 = 71 ∧ verseTotal .Greek v1_21 = 7652 := ⟨rfl, rfl⟩

/-- Romans 16:17 (Pym 115, 12028). -/
def v1_22 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omega],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Sigma, .Kappa, .Omicron, .Pi, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Chi, .Omicron, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Chi, .Eta, .Nu],
    [.Eta, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Alpha, .Theta, .Epsilon, .Tau, .Epsilon],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Iota, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_22_pair : verseCount .Greek v1_22 = 115 ∧ verseTotal .Greek v1_22 = 12028 := ⟨rfl, rfl⟩

/-- Romans 16:18 (Pym 121, 18160). -/
def v1_23 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Eta, .Mu, .Omega, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Omicron, .Upsilon],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Eta],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Omicron, .Iota, .Lambda, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Rho, .Eta, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Gamma, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Alpha, .Pi, .Alpha, .Tau, .Omega, .Sigma, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Kappa, .Alpha, .Kappa, .Omega, .Nu]
  ]
theorem v1_23_pair : verseCount .Greek v1_23 = 121 ∧ verseTotal .Greek v1_23 = 18160 := ⟨rfl, rfl⟩

/-- Romans 16:19 (Pym 97, 12061). -/
def v1_24 : VerseOf .Greek := [
    [.Eta],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Upsilon, .Pi, .Alpha, .Kappa, .Omicron, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Phi, .Iota, .Kappa, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Phi],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Chi, .Alpha, .Iota, .Rho, .Omega],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Sigma, .Omicron, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Alpha, .Kappa, .Epsilon, .Rho, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Nu]
  ]
theorem v1_24_pair : verseCount .Greek v1_24 = 97 ∧ verseTotal .Greek v1_24 = 12061 := ⟨rfl, rfl⟩

/-- Romans 16:20 (Pym 97, 15485). -/
def v1_25 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Tau, .Rho, .Iota, .Psi, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Chi, .Epsilon, .Iota],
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
theorem v1_25_pair : verseCount .Greek v1_25 = 97 ∧ verseTotal .Greek v1_25 = 15485 := ⟨rfl, rfl⟩

/-- Romans 16:21 (Pym 78, 8939). -/
def v1_26 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Iota, .Mu, .Omicron, .Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Rho, .Gamma, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Omicron, .Upsilon, .Kappa, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Sigma, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omega, .Sigma, .Iota, .Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Iota],
    [.Sigma, .Upsilon, .Gamma, .Gamma, .Epsilon, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v1_26_pair : verseCount .Greek v1_26 = 78 ∧ verseTotal .Greek v1_26 = 8939 := ⟨rfl, rfl⟩

/-- Romans 16:22 (Pym 49, 6415). -/
def v1_27 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Zeta, .Omicron, .Mu, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Tau, .Epsilon, .Rho, .Tau, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Gamma, .Rho, .Alpha, .Psi, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Lambda, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega]
  ]
theorem v1_27_pair : verseCount .Greek v1_27 = 49 ∧ verseTotal .Greek v1_27 = 6415 := ⟨rfl, rfl⟩

/-- Romans 16:23 (Pym 104, 10393). -/
def v1_28 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Gamma, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Xi, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Sigma, .Pi, .Alpha, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Rho, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Omicron, .Upsilon, .Alpha, .Rho, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal]
  ]
theorem v1_28_pair : verseCount .Greek v1_28 = 104 ∧ verseTotal .Greek v1_28 = 10393 := ⟨rfl, rfl⟩

/-- Romans 16:24 (Pym 49, 8971). -/
def v1_29 : VerseOf .Greek := [
    [.Eta],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Mu, .Eta, .Nu]
  ]
theorem v1_29_pair : verseCount .Greek v1_29 = 49 ∧ verseTotal .Greek v1_29 = 8971 := ⟨rfl, rfl⟩
