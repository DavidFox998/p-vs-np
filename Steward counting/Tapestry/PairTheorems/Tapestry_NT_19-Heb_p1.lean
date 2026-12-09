/-!
# The Tapestry — NT 19-Heb, part 1 of 1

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


/-- Hebrews 1:1 (Pym 66, 8058). -/
def v0_0 : VerseOf .Greek := [
    [.Pi, .Omicron, .Lambda, .Upsilon, .Mu, .Epsilon, .Rho, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Upsilon, .Tau, .Rho, .Omicron, .Pi, .Omega, .SigmaFinal],
    [.Pi, .Alpha, .Lambda, .Alpha, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Tau, .Rho, .Alpha, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v0_0_pair : verseCount .Greek v0_0 = 66 ∧ verseTotal .Greek v0_0 = 8058 := ⟨rfl, rfl⟩

/-- Hebrews 1:2 (Pym 90, 12417). -/
def v0_1 : VerseOf .Greek := [
    [.Epsilon, .Pi],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omega, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Upsilon, .Iota, .Omega],
    [.Omicron, .Nu],
    [.Epsilon, .Theta, .Eta, .Kappa, .Epsilon, .Nu],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Delta, .Iota],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha, .SigmaFinal]
  ]
theorem v0_1_pair : verseCount .Greek v0_1 = 90 ∧ verseTotal .Greek v0_1 = 12417 := ⟨rfl, rfl⟩

/-- Hebrews 1:3 (Pym 160, 22878). -/
def v0_2 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Omega, .Nu],
    [.Alpha, .Pi, .Alpha, .Upsilon, .Gamma, .Alpha, .Sigma, .Mu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Alpha, .Rho, .Alpha, .Kappa, .Tau, .Eta, .Rho],
    [.Tau, .Eta, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Phi, .Epsilon, .Rho, .Omega, .Nu],
    [.Tau, .Epsilon],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Omega],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Omega, .SigmaFinal],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Sigma, .Mu, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Omega, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Iota, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Delta, .Epsilon, .Xi, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Omega, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Upsilon, .Psi, .Eta, .Lambda, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_2_pair : verseCount .Greek v0_2 = 160 ∧ verseTotal .Greek v0_2 = 22878 := ⟨rfl, rfl⟩

/-- Hebrews 1:4 (Pym 77, 11619). -/
def v0_3 : VerseOf .Greek := [
    [.Tau, .Omicron, .Sigma, .Omicron, .Upsilon, .Tau, .Omega],
    [.Kappa, .Rho, .Epsilon, .Iota, .Tau, .Tau, .Omega, .Nu],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega, .Nu],
    [.Omicron, .Sigma, .Omega],
    [.Delta, .Iota, .Alpha, .Phi, .Omicron, .Rho, .Omega, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Epsilon, .Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Eta, .Kappa, .Epsilon, .Nu],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha]
  ]
theorem v0_3_pair : verseCount .Greek v0_3 = 77 ∧ verseTotal .Greek v0_3 = 11619 := ⟨rfl, rfl⟩

/-- Hebrews 1:5 (Pym 111, 12479). -/
def v0_4 : VerseOf .Greek := [
    [.Tau, .Iota, .Nu, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega, .Nu],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota],
    [.Sigma, .Upsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Kappa, .Alpha],
    [.Sigma, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .Nu]
  ]
theorem v0_4_pair : verseCount .Greek v0_4 = 111 ∧ verseTotal .Greek v0_4 = 12479 := ⟨rfl, rfl⟩

/-- Hebrews 1:6 (Pym 92, 9715). -/
def v0_5 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Iota, .Sigma, .Alpha, .Gamma, .Alpha, .Gamma, .Eta],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Tau, .Omicron, .Kappa, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Alpha, .Tau, .Omega, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_5_pair : verseCount .Greek v0_5 = 92 ∧ verseTotal .Greek v0_5 = 9715 := ⟨rfl, rfl⟩

/-- Hebrews 1:7 (Pym 91, 12335). -/
def v0_6 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Omicron],
    [.Pi, .Omicron, .Iota, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Iota, .Tau, .Omicron, .Upsilon, .Rho, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Upsilon, .Rho, .Omicron, .SigmaFinal],
    [.Phi, .Lambda, .Omicron, .Gamma, .Alpha]
  ]
theorem v0_6_pair : verseCount .Greek v0_6 = 91 ∧ verseTotal .Greek v0_6 = 12335 := ⟨rfl, rfl⟩

/-- Hebrews 1:8 (Pym 91, 11030). -/
def v0_7 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Omicron],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Rho, .Alpha, .Beta, .Delta, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .Tau, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Rho, .Alpha, .Beta, .Delta, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_7_pair : verseCount .Greek v0_7 = 91 ∧ verseTotal .Greek v0_7 = 11030 := ⟨rfl, rfl⟩

/-- Hebrews 1:9 (Pym 103, 10903). -/
def v0_8 : VerseOf .Greek := [
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Iota, .Sigma, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Omicron, .Mu, .Iota, .Alpha, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Chi, .Rho, .Iota, .Sigma, .Epsilon, .Nu],
    [.Sigma, .Epsilon],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Alpha, .Iota, .Omicron, .Nu],
    [.Alpha, .Gamma, .Alpha, .Lambda, .Lambda, .Iota, .Alpha, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Omicron, .Chi, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_8_pair : verseCount .Greek v0_8 = 103 ∧ verseTotal .Greek v0_8 = 10903 := ⟨rfl, rfl⟩

/-- Hebrews 1:10 (Pym 68, 8694). -/
def v0_9 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Kappa, .Alpha, .Tau],
    [.Alpha, .Rho, .Chi, .Alpha, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Epsilon, .Theta, .Epsilon, .Mu, .Epsilon, .Lambda, .Iota, .Omega, .Sigma, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Omega, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota]
  ]
theorem v0_9_pair : verseCount .Greek v0_9 = 68 ∧ verseTotal .Greek v0_9 = 8694 := ⟨rfl, rfl⟩

/-- Hebrews 1:11 (Pym 60, 6445). -/
def v0_10 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Alpha, .Mu, .Epsilon, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Omicron, .Nu],
    [.Pi, .Alpha, .Lambda, .Alpha, .Iota, .Omega, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_10_pair : verseCount .Greek v0_10 = 60 ∧ verseTotal .Greek v0_10 = 6445 := ⟨rfl, rfl⟩

/-- Hebrews 1:12 (Pym 92, 10351). -/
def v0_11 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Sigma, .Epsilon, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Beta, .Omicron, .Lambda, .Alpha, .Iota, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Iota, .Xi, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha, .Gamma, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Tau, .Eta],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Iota, .Psi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_11_pair : verseCount .Greek v0_11 = 92 ∧ verseTotal .Greek v0_11 = 10351 := ⟨rfl, rfl⟩

/-- Hebrews 1:13 (Pym 88, 14026). -/
def v0_12 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega, .Nu],
    [.Epsilon, .Iota, .Rho, .Eta, .Kappa, .Epsilon, .Nu],
    [.Pi, .Omicron, .Tau, .Epsilon],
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
    [.Upsilon, .Pi, .Omicron, .Pi, .Omicron, .Delta, .Iota, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Delta, .Omega, .Nu],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_12_pair : verseCount .Greek v0_12 = 88 ∧ verseTotal .Greek v0_12 = 14026 := ⟨rfl, rfl⟩

/-- Hebrews 1:14 (Pym 94, 8763). -/
def v0_13 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Lambda, .Epsilon, .Iota, .Tau, .Omicron, .Upsilon, .Rho, .Gamma, .Iota, .Kappa, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Lambda, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Epsilon, .Iota, .Nu],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .Nu]
  ]
theorem v0_13_pair : verseCount .Greek v0_13 = 94 ∧ verseTotal .Greek v0_13 = 8763 := ⟨rfl, rfl⟩

/-- Hebrews 2:1 (Pym 67, 8248). -/
def v0_14 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Tau, .Epsilon, .Rho, .Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Theta, .Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Mu, .Eta, .Pi, .Omicron, .Tau, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Rho, .Upsilon, .Omega, .Mu, .Epsilon, .Nu]
  ]
theorem v0_14_pair : verseCount .Greek v0_14 = 67 ∧ verseTotal .Greek v0_14 = 8248 := ⟨rfl, rfl⟩

/-- Hebrews 2:2 (Pym 94, 4755). -/
def v0_15 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Delta, .Iota],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega, .Nu],
    [.Lambda, .Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Beta, .Epsilon, .Beta, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Alpha, .Sigma, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Omicron, .Eta],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Nu],
    [.Epsilon, .Nu, .Delta, .Iota, .Kappa, .Omicron, .Nu],
    [.Mu, .Iota, .Sigma, .Theta, .Alpha, .Pi, .Omicron, .Delta, .Omicron, .Sigma, .Iota, .Alpha, .Nu]
  ]
theorem v0_15_pair : verseCount .Greek v0_15 = 94 ∧ verseTotal .Greek v0_15 = 4755 := ⟨rfl, rfl⟩

/-- Hebrews 2:3 (Pym 117, 15154). -/
def v0_16 : VerseOf .Greek := [
    [.Pi, .Omega, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Phi, .Epsilon, .Upsilon, .Xi, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Tau, .Eta, .Lambda, .Iota, .Kappa, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Alpha, .Mu, .Epsilon, .Lambda, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Eta, .Nu],
    [.Lambda, .Alpha, .Beta, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Beta, .Epsilon, .Beta, .Alpha, .Iota, .Omega, .Theta, .Eta]
  ]
theorem v0_16_pair : verseCount .Greek v0_16 = 117 ∧ verseTotal .Greek v0_16 = 15154 := ⟨rfl, rfl⟩

/-- Hebrews 2:4 (Pym 111, 11296). -/
def v0_17 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Pi, .Iota, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Epsilon, .Rho, .Alpha, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Kappa, .Iota, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Rho, .Iota, .Sigma, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Eta, .Sigma, .Iota, .Nu]
  ]
theorem v0_17_pair : verseCount .Greek v0_17 = 111 ∧ verseTotal .Greek v0_17 = 11296 := ⟨rfl, rfl⟩

/-- Hebrews 2:5 (Pym 60, 5091). -/
def v0_18 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Tau, .Alpha, .Xi, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Eta, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu]
  ]
theorem v0_18_pair : verseCount .Greek v0_18 = 60 ∧ verseTotal .Greek v0_18 = 5091 := ⟨rfl, rfl⟩

/-- Hebrews 2:6 (Pym 86, 11507). -/
def v0_19 : VerseOf .Greek := [
    [.Delta, .Iota, .Epsilon, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Alpha, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Omicron, .Upsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Iota, .Mu, .Nu, .Eta, .Sigma, .Kappa, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Kappa, .Epsilon, .Pi, .Tau, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_19_pair : verseCount .Greek v0_19 = 86 ∧ verseTotal .Greek v0_19 = 11507 := ⟨rfl, rfl⟩

/-- Hebrews 2:7 (Pym 59, 8581). -/
def v0_20 : VerseOf .Greek := [
    [.Eta, .Lambda, .Alpha, .Tau, .Tau, .Omega, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Beta, .Rho, .Alpha, .Chi, .Upsilon],
    [.Tau, .Iota],
    [.Pi, .Alpha, .Rho],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Mu, .Eta],
    [.Epsilon, .Sigma, .Tau, .Epsilon, .Phi, .Alpha, .Nu, .Omega, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_20_pair : verseCount .Greek v0_20 = 59 ∧ verseTotal .Greek v0_20 = 8581 := ⟨rfl, rfl⟩

/-- Hebrews 2:8 (Pym 119, 19758). -/
def v0_21 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Upsilon, .Pi, .Epsilon, .Tau, .Alpha, .Xi, .Alpha, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron, .Kappa, .Alpha, .Tau, .Omega],
    [.Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Delta, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Xi, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Alpha, .Phi, .Eta, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Nu, .Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Kappa, .Tau, .Omicron, .Nu],
    [.Nu, .Upsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Pi, .Omega],
    [.Omicron, .Rho, .Omega, .Mu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Upsilon, .Pi, .Omicron, .Tau, .Epsilon, .Tau, .Alpha, .Gamma, .Mu, .Epsilon, .Nu, .Alpha]
  ]
theorem v0_21_pair : verseCount .Greek v0_21 = 119 ∧ verseTotal .Greek v0_21 = 19758 := ⟨rfl, rfl⟩

/-- Hebrews 2:9 (Pym 131, 16529). -/
def v0_22 : VerseOf .Greek := [
    [.Tau, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Beta, .Rho, .Alpha, .Chi, .Upsilon],
    [.Tau, .Iota],
    [.Pi, .Alpha, .Rho],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta, .Lambda, .Alpha, .Tau, .Tau, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Theta, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Delta, .Omicron, .Xi, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Mu, .Eta],
    [.Epsilon, .Sigma, .Tau, .Epsilon, .Phi, .Alpha, .Nu, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Gamma, .Epsilon, .Upsilon, .Sigma, .Eta, .Tau, .Alpha, .Iota],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_22_pair : verseCount .Greek v0_22 = 131 ∧ verseTotal .Greek v0_22 = 16529 := ⟨rfl, rfl⟩

/-- Hebrews 2:10 (Pym 114, 14429). -/
def v0_23 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Rho, .Epsilon, .Pi, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Iota],
    [.Omicron, .Nu],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota],
    [.Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Alpha, .Gamma, .Alpha, .Gamma, .Omicron, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Chi, .Eta, .Gamma, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Alpha, .Theta, .Eta, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omega, .Sigma, .Alpha, .Iota]
  ]
theorem v0_23_pair : verseCount .Greek v0_23 = 114 ∧ verseTotal .Greek v0_23 = 14429 := ⟨rfl, rfl⟩

/-- Hebrews 2:11 (Pym 86, 8048). -/
def v0_24 : VerseOf .Greek := [
    [.Omicron],
    [.Tau, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Gamma, .Iota, .Alpha, .Zeta, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Gamma, .Iota, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Xi],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Iota],
    [.Eta, .Nu],
    [.Alpha, .Iota, .Tau, .Iota, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Iota, .Nu]
  ]
theorem v0_24_pair : verseCount .Greek v0_24 = 86 ∧ verseTotal .Greek v0_24 = 8048 := ⟨rfl, rfl⟩

/-- Hebrews 2:12 (Pym 61, 8289). -/
def v0_25 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Alpha, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omega],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Nu, .Eta, .Sigma, .Omega],
    [.Sigma, .Epsilon]
  ]
theorem v0_25_pair : verseCount .Greek v0_25 = 61 ∧ verseTotal .Greek v0_25 = 8289 := ⟨rfl, rfl⟩

/-- Hebrews 2:13 (Pym 72, 7467). -/
def v0_26 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Alpha],
    [.Alpha],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal]
  ]
theorem v0_26_pair : verseCount .Greek v0_26 = 72 ∧ verseTotal .Greek v0_26 = 7467 := ⟨rfl, rfl⟩

/-- Hebrews 2:14 (Pym 149, 18465). -/
def v0_27 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Alpha],
    [.Kappa, .Epsilon, .Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Eta, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Pi, .Lambda, .Eta, .Sigma, .Iota, .Omega, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Sigma, .Chi, .Epsilon, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Gamma, .Eta, .Sigma, .Eta],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Kappa, .Rho, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau],
    [.Epsilon, .Sigma, .Tau, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .Nu]
  ]
theorem v0_27_pair : verseCount .Greek v0_27 = 149 ∧ verseTotal .Greek v0_27 = 18465 := ⟨rfl, rfl⟩

/-- Hebrews 2:15 (Pym 66, 7870). -/
def v0_28 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Alpha, .Lambda, .Lambda, .Alpha, .Xi, .Eta],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Sigma, .Omicron, .Iota],
    [.Phi, .Omicron, .Beta, .Omega],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Zeta, .Eta, .Nu],
    [.Epsilon, .Nu, .Omicron, .Chi, .Omicron, .Iota],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_28_pair : verseCount .Greek v0_28 = 66 ∧ verseTotal .Greek v0_28 = 7870 := ⟨rfl, rfl⟩

/-- Hebrews 2:16 (Pym 62, 4301). -/
def v0_29 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Eta, .Pi, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Epsilon, .Pi, .Iota, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_29_pair : verseCount .Greek v0_29 = 62 ∧ verseTotal .Greek v0_29 = 4301 := ⟨rfl, rfl⟩

/-- Hebrews 2:17 (Pym 123, 13245). -/
def v0_30 : VerseOf .Greek := [
    [.Omicron, .Theta, .Epsilon, .Nu],
    [.Omega, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Mu, .Omega, .Nu],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Iota, .Lambda, .Alpha, .Sigma, .Kappa, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon]
  ]
theorem v0_30_pair : verseCount .Greek v0_30 = 123 ∧ verseTotal .Greek v0_30 = 13245 := ⟨rfl, rfl⟩

/-- Hebrews 2:18 (Pym 61, 5201). -/
def v0_31 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Omega],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Epsilon, .Pi, .Omicron, .Nu, .Theta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Beta, .Omicron, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Iota]
  ]
theorem v0_31_pair : verseCount .Greek v0_31 = 61 ∧ verseTotal .Greek v0_31 = 5201 := ⟨rfl, rfl⟩

/-- Hebrews 3:1 (Pym 96, 10130). -/
def v0_32 : VerseOf .Greek := [
    [.Omicron, .Theta, .Epsilon, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Alpha, .Gamma, .Iota, .Omicron, .Iota],
    [.Kappa, .Lambda, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Iota, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Omicron, .Chi, .Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Nu, .Omicron, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Iota, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu]
  ]
theorem v0_32_pair : verseCount .Greek v0_32 = 96 ∧ verseTotal .Greek v0_32 = 10130 := ⟨rfl, rfl⟩

/-- Hebrews 3:2 (Pym 50, 9686). -/
def v0_33 : VerseOf .Greek := [
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Omicron, .Nu, .Tau, .Alpha],
    [.Tau, .Omega],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Iota, .Kappa, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_33_pair : verseCount .Greek v0_33 = 50 ∧ verseTotal .Greek v0_33 = 9686 := ⟨rfl, rfl⟩

/-- Hebrews 3:3 (Pym 87, 10144). -/
def v0_34 : VerseOf .Greek := [
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .Nu],
    [.Eta, .Xi, .Iota, .Omega, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta],
    [.Omicron, .Sigma, .Omicron, .Nu],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu, .Alpha],
    [.Tau, .Iota, .Mu, .Eta, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon],
    [.Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Kappa, .Epsilon, .Upsilon, .Alpha, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_34_pair : verseCount .Greek v0_34 = 87 ∧ verseTotal .Greek v0_34 = 10144 := ⟨rfl, rfl⟩

/-- Hebrews 3:4 (Pym 57, 5350). -/
def v0_35 : VerseOf .Greek := [
    [.Pi, .Alpha, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Kappa, .Epsilon, .Upsilon, .Alpha, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Kappa, .Epsilon, .Upsilon, .Alpha, .Sigma, .Alpha, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal]
  ]
theorem v0_35_pair : verseCount .Greek v0_35 = 57 ∧ verseTotal .Greek v0_35 = 5350 := ⟨rfl, rfl⟩

/-- Hebrews 3:5 (Pym 71, 12542). -/
def v0_36 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omicron, .Lambda, .Omega],
    [.Tau, .Omega],
    [.Omicron, .Iota, .Kappa, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Theta, .Epsilon, .Rho, .Alpha, .Pi, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Lambda, .Alpha, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu]
  ]
theorem v0_36_pair : verseCount .Greek v0_36 = 71 ∧ verseTotal .Greek v0_36 = 12542 := ⟨rfl, rfl⟩

/-- Hebrews 3:6 (Pym 95, 11637). -/
def v0_37 : VerseOf .Greek := [
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omega, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Mu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Chi, .Omega, .Mu, .Epsilon, .Nu]
  ]
theorem v0_37_pair : verseCount .Greek v0_37 = 95 ∧ verseTotal .Greek v0_37 = 11637 := ⟨rfl, rfl⟩

/-- Hebrews 3:7 (Pym 59, 7387). -/
def v0_38 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Eta, .Tau, .Epsilon]
  ]
theorem v0_38_pair : verseCount .Greek v0_38 = 59 ∧ verseTotal .Greek v0_38 = 7387 := ⟨rfl, rfl⟩

/-- Hebrews 3:8 (Pym 78, 10760). -/
def v0_39 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Sigma, .Kappa, .Lambda, .Eta, .Rho, .Upsilon, .Nu, .Eta, .Tau, .Epsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Rho, .Alpha, .Pi, .Iota, .Kappa, .Rho, .Alpha, .Sigma, .Mu, .Omega],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Rho, .Eta, .Mu, .Omega]
  ]
theorem v0_39_pair : verseCount .Greek v0_39 = 78 ∧ verseTotal .Greek v0_39 = 10760 := ⟨rfl, rfl⟩

/-- Hebrews 3:9 (Pym 52, 4484). -/
def v0_40 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Alpha, .Sigma, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_40_pair : verseCount .Greek v0_40 = 52 ∧ verseTotal .Greek v0_40 = 4484 := ⟨rfl, rfl⟩

/-- Hebrews 3:10 (Pym 96, 11272). -/
def v0_41 : VerseOf .Greek := [
    [.Tau, .Epsilon, .Sigma, .Sigma, .Epsilon, .Rho, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Tau, .Eta],
    [.Delta, .Iota, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Chi, .Theta, .Iota, .Sigma, .Alpha],
    [.Tau, .Eta],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Alpha, .Epsilon, .Iota],
    [.Pi, .Lambda, .Alpha, .Nu, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Nu, .Omega, .Sigma, .Alpha, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Omicron, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_41_pair : verseCount .Greek v0_41 = 96 ∧ verseTotal .Greek v0_41 = 11272 := ⟨rfl, rfl⟩

/-- Hebrews 3:11 (Pym 52, 6612). -/
def v0_42 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Omega, .Mu, .Omicron, .Sigma, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Rho, .Gamma, .Eta],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Pi, .Alpha, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_42_pair : verseCount .Greek v0_42 = 52 ∧ verseTotal .Greek v0_42 = 6612 := ⟨rfl, rfl⟩

/-- Hebrews 3:12 (Pym 81, 8965). -/
def v0_43 : VerseOf .Greek := [
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Mu, .Eta, .Pi, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Iota, .Nu, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Alpha],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Zeta, .Omega, .Nu, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_43_pair : verseCount .Greek v0_43 = 81 ∧ verseTotal .Greek v0_43 = 8965 := ⟨rfl, rfl⟩

/-- Hebrews 3:13 (Pym 101, 9760). -/
def v0_44 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Theta],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Eta, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Alpha, .Chi, .Rho, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Sigma, .Kappa, .Lambda, .Eta, .Rho, .Upsilon, .Nu, .Theta, .Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Pi, .Alpha, .Tau, .Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_44_pair : verseCount .Greek v0_44 = 101 ∧ verseTotal .Greek v0_44 = 9760 := ⟨rfl, rfl⟩

/-- Hebrews 3:14 (Pym 84, 11846). -/
def v0_45 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Omicron, .Chi, .Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Alpha, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Alpha, .Nu, .Pi, .Epsilon, .Rho],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Rho, .Chi, .Eta, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Mu, .Epsilon, .Chi, .Rho, .Iota],
    [.Tau, .Epsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Beta, .Epsilon, .Beta, .Alpha, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Chi, .Omega, .Mu, .Epsilon, .Nu]
  ]
theorem v0_45_pair : verseCount .Greek v0_45 = 84 ∧ verseTotal .Greek v0_45 = 11846 := ⟨rfl, rfl⟩

/-- Hebrews 3:15 (Pym 87, 13072). -/
def v0_46 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Eta, .Tau, .Epsilon],
    [.Mu, .Eta],
    [.Sigma, .Kappa, .Lambda, .Eta, .Rho, .Upsilon, .Nu, .Eta, .Tau, .Epsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Rho, .Alpha, .Pi, .Iota, .Kappa, .Rho, .Alpha, .Sigma, .Mu, .Omega]
  ]
theorem v0_46_pair : verseCount .Greek v0_46 = 87 ∧ verseTotal .Greek v0_46 = 13072 := ⟨rfl, rfl⟩

/-- Hebrews 3:16 (Pym 73, 8184). -/
def v0_47 : VerseOf .Greek := [
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Pi, .Iota, .Kappa, .Rho, .Alpha, .Nu, .Alpha, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Alpha, .Iota, .Gamma, .Upsilon, .Pi, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_47_pair : verseCount .Greek v0_47 = 73 ∧ verseTotal .Greek v0_47 = 8184 := ⟨rfl, rfl⟩

/-- Hebrews 3:17 (Pym 75, 10502). -/
def v0_48 : VerseOf .Greek := [
    [.Tau, .Iota, .Sigma, .Iota, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Chi, .Theta, .Iota, .Sigma, .Epsilon, .Nu],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Epsilon, .Rho, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Tau, .Eta],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Eta, .Sigma, .Alpha, .Sigma, .Iota, .Nu],
    [.Omega, .Nu],
    [.Tau, .Alpha],
    [.Kappa, .Omega, .Lambda, .Alpha],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Rho, .Eta, .Mu, .Omega]
  ]
theorem v0_48_pair : verseCount .Greek v0_48 = 75 ∧ verseTotal .Greek v0_48 = 10502 := ⟨rfl, rfl⟩

/-- Hebrews 3:18 (Pym 68, 6896). -/
def v0_49 : VerseOf .Greek := [
    [.Tau, .Iota, .Sigma, .Iota, .Nu],
    [.Delta, .Epsilon],
    [.Omega, .Mu, .Omicron, .Sigma, .Epsilon, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Pi, .Alpha, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Iota, .Theta, .Eta, .Sigma, .Alpha, .Sigma, .Iota, .Nu]
  ]
theorem v0_49_pair : verseCount .Greek v0_49 = 68 ∧ verseTotal .Greek v0_49 = 6896 := ⟨rfl, rfl⟩

/-- Hebrews 3:19 (Pym 46, 2911). -/
def v0_50 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Delta, .Upsilon, .Nu, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Delta, .Iota],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Iota, .Alpha, .Nu]
  ]
theorem v0_50_pair : verseCount .Greek v0_50 = 46 ∧ verseTotal .Greek v0_50 = 2911 := ⟨rfl, rfl⟩

/-- Hebrews 4:1 (Pym 96, 9862). -/
def v0_51 : VerseOf .Greek := [
    [.Phi, .Omicron, .Beta, .Eta, .Theta, .Omega, .Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Mu, .Eta, .Pi, .Omicron, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Epsilon, .Iota, .Pi, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Pi, .Alpha, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Omicron, .Kappa, .Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Eta, .Kappa, .Epsilon, .Nu, .Alpha, .Iota]
  ]
theorem v0_51_pair : verseCount .Greek v0_51 = 96 ∧ verseTotal .Greek v0_51 = 9862 := ⟨rfl, rfl⟩

/-- Hebrews 4:2 (Pym 115, 10047). -/
def v0_52 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Upsilon, .Eta, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Theta, .Alpha, .Pi, .Epsilon, .Rho],
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Iota],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon, .Kappa],
    [.Omega, .Phi, .Epsilon, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Epsilon, .Kappa, .Epsilon, .Rho, .Alpha, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Sigma, .Iota, .Nu]
  ]
theorem v0_52_pair : verseCount .Greek v0_52 = 115 ∧ verseTotal .Greek v0_52 = 10047 := ⟨rfl, rfl⟩

/-- Hebrews 4:3 (Pym 147, 17480). -/
def v0_53 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Pi, .Alpha, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Rho, .Eta, .Kappa, .Epsilon, .Nu],
    [.Omega, .SigmaFinal],
    [.Omega, .Mu, .Omicron, .Sigma, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Rho, .Gamma, .Eta],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Pi, .Alpha, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota, .Tau, .Omicron, .Iota],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Nu, .Eta, .Theta, .Epsilon, .Nu, .Tau, .Omega, .Nu]
  ]
theorem v0_53_pair : verseCount .Greek v0_53 = 147 ∧ verseTotal .Greek v0_53 = 17480 := ⟨rfl, rfl⟩

/-- Hebrews 4:4 (Pym 89, 10766). -/
def v0_54 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Rho, .Eta, .Kappa, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Beta, .Delta, .Omicron, .Mu, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Pi, .Alpha, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Tau, .Eta],
    [.Epsilon, .Beta, .Delta, .Omicron, .Mu, .Eta],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_54_pair : verseCount .Greek v0_54 = 89 ∧ verseTotal .Greek v0_54 = 10766 := ⟨rfl, rfl⟩

/-- Hebrews 4:5 (Pym 49, 5574). -/
def v0_55 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Pi, .Alpha, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_55_pair : verseCount .Greek v0_55 = 49 ∧ verseTotal .Greek v0_55 = 5574 := ⟨rfl, rfl⟩

/-- Hebrews 4:6 (Pym 90, 6240). -/
def v0_56 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Iota, .Pi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Sigma, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Delta, .Iota],
    [.Alpha, .Pi, .Epsilon, .Iota, .Theta, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v0_56_pair : verseCount .Greek v0_56 = 90 ∧ verseTotal .Greek v0_56 = 6240 := ⟨rfl, rfl⟩

/-- Hebrews 4:7 (Pym 130, 15299). -/
def v0_57 : VerseOf .Greek := [
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Omicron, .Rho, .Iota, .Zeta, .Epsilon, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron, .Sigma, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Epsilon, .Iota, .Rho, .Eta, .Tau, .Alpha, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Eta, .Tau, .Epsilon],
    [.Mu, .Eta],
    [.Sigma, .Kappa, .Lambda, .Eta, .Rho, .Upsilon, .Nu, .Eta, .Tau, .Epsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_57_pair : verseCount .Greek v0_57 = 130 ∧ verseTotal .Greek v0_57 = 15299 := ⟨rfl, rfl⟩

/-- Hebrews 4:8 (Pym 62, 6228). -/
def v0_58 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Pi, .Alpha, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Lambda, .Lambda, .Eta, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal]
  ]
theorem v0_58_pair : verseCount .Greek v0_58 = 62 ∧ verseTotal .Greek v0_58 = 6228 := ⟨rfl, rfl⟩

/-- Hebrews 4:9 (Pym 37, 4905). -/
def v0_59 : VerseOf .Greek := [
    [.Alpha, .Rho, .Alpha],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Iota, .Pi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Iota, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Lambda, .Alpha, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_59_pair : verseCount .Greek v0_59 = 37 ∧ verseTotal .Greek v0_59 = 4905 := ⟨rfl, rfl⟩

/-- Hebrews 4:10 (Pym 88, 13298). -/
def v0_60 : VerseOf .Greek := [
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Pi, .Alpha, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Pi, .Alpha, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Iota, .Delta, .Iota, .Omega, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal]
  ]
theorem v0_60_pair : verseCount .Greek v0_60 = 88 ∧ verseTotal .Greek v0_60 = 13298 := ⟨rfl, rfl⟩

/-- Hebrews 4:11 (Pym 89, 9798). -/
def v0_61 : VerseOf .Greek := [
    [.Sigma, .Pi, .Omicron, .Upsilon, .Delta, .Alpha, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Pi, .Alpha, .Upsilon, .Sigma, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron, .Delta, .Epsilon, .Iota, .Gamma, .Mu, .Alpha, .Tau, .Iota],
    [.Pi, .Epsilon, .Sigma, .Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Iota, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_61_pair : verseCount .Greek v0_61 = 89 ∧ verseTotal .Greek v0_61 = 9798 := ⟨rfl, rfl⟩

/-- Hebrews 4:12 (Pym 164, 19443). -/
def v0_62 : VerseOf .Greek := [
    [.Zeta, .Omega, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Epsilon, .Rho, .Gamma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Mu, .Omega, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Mu, .Alpha, .Chi, .Alpha, .Iota, .Rho, .Alpha, .Nu],
    [.Delta, .Iota, .Sigma, .Tau, .Omicron, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Iota, .Kappa, .Nu, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Mu, .Epsilon, .Rho, .Iota, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Psi, .Upsilon, .Chi, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Rho, .Mu, .Omega, .Nu],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Upsilon, .Epsilon, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Rho, .Iota, .Tau, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu, .Theta, .Upsilon, .Mu, .Eta, .Sigma, .Epsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Nu, .Omicron, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_62_pair : verseCount .Greek v0_62 = 164 ∧ verseTotal .Greek v0_62 = 19443 := ⟨rfl, rfl⟩

/-- Hebrews 4:13 (Pym 98, 11240). -/
def v0_63 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Tau, .Iota, .Sigma, .Iota, .SigmaFinal],
    [.Alpha, .Phi, .Alpha, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Gamma, .Upsilon, .Mu, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Epsilon, .Tau, .Rho, .Alpha, .Chi, .Eta, .Lambda, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Alpha],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal]
  ]
theorem v0_63_pair : verseCount .Greek v0_63 = 98 ∧ verseTotal .Greek v0_63 = 11240 := ⟨rfl, rfl⟩

/-- Hebrews 4:14 (Pym 86, 11059). -/
def v0_64 : VerseOf .Greek := [
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Alpha],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Nu],
    [.Delta, .Iota, .Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Omicron, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Rho, .Alpha, .Tau, .Omega, .Mu, .Epsilon, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_64_pair : verseCount .Greek v0_64 = 86 ∧ verseTotal .Greek v0_64 = 11059 := ⟨rfl, rfl⟩

/-- Hebrews 4:15 (Pym 107, 10454). -/
def v0_65 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Alpha],
    [.Mu, .Eta],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Mu, .Pi, .Alpha, .Theta, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Pi, .Epsilon, .Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Theta],
    [.Omicron, .Mu, .Omicron, .Iota, .Omicron, .Tau, .Eta, .Tau, .Alpha],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_65_pair : verseCount .Greek v0_65 = 107 ∧ verseTotal .Greek v0_65 = 10454 := ⟨rfl, rfl⟩

/-- Hebrews 4:16 (Pym 94, 12011). -/
def v0_66 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Rho, .Chi, .Omega, .Mu, .Epsilon, .Theta, .Alpha],
    [.Omicron, .Upsilon, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omega],
    [.Theta, .Rho, .Omicron, .Nu, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Lambda, .Alpha, .Beta, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Epsilon, .Upsilon, .Rho, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Upsilon, .Kappa, .Alpha, .Iota, .Rho, .Omicron, .Nu],
    [.Beta, .Omicron, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v0_66_pair : verseCount .Greek v0_66 = 94 ∧ verseTotal .Greek v0_66 = 12011 := ⟨rfl, rfl⟩

/-- Hebrews 5:1 (Pym 110, 14024). -/
def v0_67 : VerseOf .Greek := [
    [.Pi, .Alpha, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Tau, .Alpha, .Tau, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Phi, .Epsilon, .Rho, .Eta],
    [.Delta, .Omega, .Rho, .Alpha],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Omega, .Nu]
  ]
theorem v0_67_pair : verseCount .Greek v0_67 = 110 ∧ verseTotal .Greek v0_67 = 14024 := ⟨rfl, rfl⟩

/-- Hebrews 5:2 (Pym 78, 6225). -/
def v0_68 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Rho, .Iota, .Omicron, .Pi, .Alpha, .Theta, .Epsilon, .Iota, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Nu, .Omicron, .Omicron, .Upsilon, .Sigma, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Lambda, .Alpha, .Nu, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Kappa, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v0_68_pair : verseCount .Greek v0_68 = 78 ∧ verseTotal .Greek v0_68 = 6225 := ⟨rfl, rfl⟩

/-- Hebrews 5:3 (Pym 72, 9714). -/
def v0_69 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Phi, .Epsilon, .Rho, .Epsilon, .Iota, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Omega, .Nu]
  ]
theorem v0_69_pair : verseCount .Greek v0_69 = 72 ∧ verseTotal .Greek v0_69 = 9714 := ⟨rfl, rfl⟩

/-- Hebrews 5:4 (Pym 70, 8972). -/
def v0_70 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Chi],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Iota, .SigmaFinal],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota],
    [.Tau, .Eta, .Nu],
    [.Tau, .Iota, .Mu, .Eta, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Alpha, .Rho, .Omega, .Nu]
  ]
theorem v0_70_pair : verseCount .Greek v0_70 = 70 ∧ verseTotal .Greek v0_70 = 8972 := ⟨rfl, rfl⟩

/-- Hebrews 5:5 (Pym 102, 11916). -/
def v0_71 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Chi],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Delta, .Omicron, .Xi, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Alpha],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota],
    [.Sigma, .Upsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Kappa, .Alpha],
    [.Sigma, .Epsilon]
  ]
theorem v0_71_pair : verseCount .Greek v0_71 = 102 ∧ verseTotal .Greek v0_71 = 11916 := ⟨rfl, rfl⟩

/-- Hebrews 5:6 (Pym 61, 7216). -/
def v0_72 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Sigma, .Upsilon],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Tau, .Alpha, .Xi, .Iota, .Nu],
    [.Mu, .Epsilon, .Lambda, .Chi, .Iota, .Sigma, .Epsilon, .Delta, .Epsilon, .Kappa]
  ]
theorem v0_72_pair : verseCount .Greek v0_72 = 61 ∧ verseTotal .Greek v0_72 = 7216 := ⟨rfl, rfl⟩

/-- Hebrews 5:7 (Pym 155, 16384). -/
def v0_73 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Kappa, .Epsilon, .Tau, .Eta, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Sigma, .Omega, .Zeta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Kappa, .Rho, .Alpha, .Upsilon, .Gamma, .Eta, .SigmaFinal],
    [.Iota, .Sigma, .Chi, .Upsilon, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Alpha, .Kappa, .Rho, .Upsilon, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Upsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_73_pair : verseCount .Greek v0_73 = 155 ∧ verseTotal .Greek v0_73 = 16384 := ⟨rfl, rfl⟩

/-- Hebrews 5:8 (Pym 38, 4344). -/
def v0_74 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota, .Pi, .Epsilon, .Rho],
    [.Omega, .Nu],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Mu, .Alpha, .Theta, .Epsilon, .Nu],
    [.Alpha, .Phi],
    [.Omega, .Nu],
    [.Epsilon, .Pi, .Alpha, .Theta, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Upsilon, .Pi, .Alpha, .Kappa, .Omicron, .Eta, .Nu]
  ]
theorem v0_74_pair : verseCount .Greek v0_74 = 38 ∧ verseTotal .Greek v0_74 = 4344 := ⟨rfl, rfl⟩

/-- Hebrews 5:9 (Pym 65, 9517). -/
def v0_75 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omega, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Iota, .Tau, .Iota, .Omicron, .SigmaFinal],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_75_pair : verseCount .Greek v0_75 = 65 ∧ verseTotal .Greek v0_75 = 9517 := ⟨rfl, rfl⟩

/-- Hebrews 5:10 (Pym 55, 6498). -/
def v0_76 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Alpha, .Gamma, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Tau, .Alpha, .Xi, .Iota, .Nu],
    [.Mu, .Epsilon, .Lambda, .Chi, .Iota, .Sigma, .Epsilon, .Delta, .Epsilon, .Kappa]
  ]
theorem v0_76_pair : verseCount .Greek v0_76 = 55 ∧ verseTotal .Greek v0_76 = 6498 := ⟨rfl, rfl⟩

/-- Hebrews 5:11 (Pym 71, 6301). -/
def v0_77 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Omicron, .Upsilon],
    [.Pi, .Omicron, .Lambda, .Upsilon, .SigmaFinal],
    [.Eta, .Mu, .Iota, .Nu],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Upsilon, .Sigma, .Epsilon, .Rho, .Mu, .Eta, .Nu, .Epsilon, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Iota],
    [.Nu, .Omega, .Theta, .Rho, .Omicron, .Iota],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Alpha, .Tau, .Epsilon],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v0_77_pair : verseCount .Greek v0_77 = 71 ∧ verseTotal .Greek v0_77 = 6301 := ⟨rfl, rfl⟩

/-- Hebrews 5:12 (Pym 160, 18933). -/
def v0_78 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Tau, .Alpha],
    [.Sigma, .Tau, .Omicron, .Iota, .Chi, .Epsilon, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Lambda, .Omicron, .Gamma, .Iota, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Alpha, .Tau, .Epsilon],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Alpha, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Sigma, .Tau, .Epsilon, .Rho, .Epsilon, .Alpha, .SigmaFinal],
    [.Tau, .Rho, .Omicron, .Phi, .Eta, .SigmaFinal]
  ]
theorem v0_78_pair : verseCount .Greek v0_78 = 160 ∧ verseTotal .Greek v0_78 = 18933 := ⟨rfl, rfl⟩

/-- Hebrews 5:13 (Pym 59, 5979). -/
def v0_79 : VerseOf .Greek := [
    [.Pi, .Alpha, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Chi, .Omega, .Nu],
    [.Gamma, .Alpha, .Lambda, .Alpha, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Nu, .Eta, .Pi, .Iota, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_79_pair : verseCount .Greek v0_79 = 59 ∧ verseTotal .Greek v0_79 = 5979 := ⟨rfl, rfl⟩

/-- Hebrews 5:14 (Pym 98, 10863). -/
def v0_80 : VerseOf .Greek := [
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Sigma, .Tau, .Epsilon, .Rho, .Epsilon, .Alpha],
    [.Tau, .Rho, .Omicron, .Phi, .Eta],
    [.Tau, .Omega, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Xi, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Alpha, .Iota, .Sigma, .Theta, .Eta, .Tau, .Eta, .Rho, .Iota, .Alpha],
    [.Gamma, .Epsilon, .Gamma, .Upsilon, .Mu, .Nu, .Alpha, .Sigma, .Mu, .Epsilon, .Nu, .Alpha],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Rho, .Iota, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Upsilon]
  ]
theorem v0_80_pair : verseCount .Greek v0_80 = 98 ∧ verseTotal .Greek v0_80 = 10863 := ⟨rfl, rfl⟩

/-- Hebrews 6:1 (Pym 129, 14331). -/
def v0_81 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Alpha, .Phi, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omicron, .Tau, .Eta, .Tau, .Alpha],
    [.Phi, .Epsilon, .Rho, .Omega, .Mu, .Epsilon, .Theta, .Alpha],
    [.Mu, .Eta],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Theta, .Epsilon, .Mu, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Theta, .Epsilon, .Omicron, .Nu]
  ]
theorem v0_81_pair : verseCount .Greek v0_81 = 129 ∧ verseTotal .Greek v0_81 = 14331 := ⟨rfl, rfl⟩

/-- Hebrews 6:2 (Pym 69, 10545). -/
def v0_82 : VerseOf .Greek := [
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Mu, .Omega, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Chi, .Eta, .Nu],
    [.Epsilon, .Pi, .Iota, .Theta, .Epsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Chi, .Epsilon, .Iota, .Rho, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Rho, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_82_pair : verseCount .Greek v0_82 = 69 ∧ verseTotal .Greek v0_82 = 10545 := ⟨rfl, rfl⟩

/-- Hebrews 6:3 (Pym 36, 2887). -/
def v0_83 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Alpha, .Nu, .Pi, .Epsilon, .Rho],
    [.Epsilon, .Pi, .Iota, .Tau, .Rho, .Epsilon, .Pi, .Eta],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal]
  ]
theorem v0_83_pair : verseCount .Greek v0_83 = 36 ∧ verseTotal .Greek v0_83 = 2887 := ⟨rfl, rfl⟩

/-- Hebrews 6:4 (Pym 100, 13435). -/
def v0_84 : VerseOf .Greek := [
    [.Alpha, .Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Alpha, .Xi],
    [.Phi, .Omega, .Tau, .Iota, .Sigma, .Theta, .Epsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Gamma, .Epsilon, .Upsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omega, .Rho, .Epsilon, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Omicron, .Chi, .Omicron, .Upsilon, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Eta, .Theta, .Epsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_84_pair : verseCount .Greek v0_84 = 100 ∧ verseTotal .Greek v0_84 = 13435 := ⟨rfl, rfl⟩

/-- Hebrews 6:5 (Pym 52, 5150). -/
def v0_85 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Gamma, .Epsilon, .Upsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Rho, .Eta, .Mu, .Alpha],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_85_pair : verseCount .Greek v0_85 = 52 ∧ verseTotal .Greek v0_85 = 5150 := ⟨rfl, rfl⟩

/-- Hebrews 6:6 (Pym 100, 8725). -/
def v0_86 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Pi, .Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Alpha, .Nu, .Alpha, .Kappa, .Alpha, .Iota, .Nu, .Iota, .Zeta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Iota, .Alpha, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Epsilon, .Iota, .Gamma, .Mu, .Alpha, .Tau, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v0_86_pair : verseCount .Greek v0_86 = 100 ∧ verseTotal .Greek v0_86 = 8725 := ⟨rfl, rfl⟩

/-- Hebrews 6:7 (Pym 125, 12137). -/
def v0_87 : VerseOf .Greek := [
    [.Gamma, .Eta],
    [.Gamma, .Alpha, .Rho],
    [.Eta],
    [.Pi, .Iota, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .Kappa, .Iota, .SigmaFinal],
    [.Upsilon, .Epsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Kappa, .Tau, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Beta, .Omicron, .Tau, .Alpha, .Nu, .Eta, .Nu],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Iota],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Omega, .Rho, .Gamma, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_87_pair : verseCount .Greek v0_87 = 125 ∧ verseTotal .Greek v0_87 = 12137 := ⟨rfl, rfl⟩

/-- Hebrews 6:8 (Pym 71, 6564). -/
def v0_88 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Phi, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Delta, .Epsilon],
    [.Alpha, .Kappa, .Alpha, .Nu, .Theta, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Rho, .Iota, .Beta, .Omicron, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Delta, .Omicron, .Kappa, .Iota, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .SigmaFinal],
    [.Eta, .SigmaFinal],
    [.Tau, .Omicron],
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_88_pair : verseCount .Greek v0_88 = 71 ∧ verseTotal .Greek v0_88 = 6564 := ⟨rfl, rfl⟩

/-- Hebrews 6:9 (Pym 75, 8222). -/
def v0_89 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Pi, .Epsilon, .Iota, .Sigma, .Mu, .Epsilon, .Theta, .Alpha],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota],
    [.Tau, .Alpha],
    [.Kappa, .Rho, .Epsilon, .Iota, .Sigma, .Sigma, .Omicron, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Alpha],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu]
  ]
theorem v0_89_pair : verseCount .Greek v0_89 = 75 ∧ verseTotal .Greek v0_89 = 8222 := ⟨rfl, rfl⟩

/-- Hebrews 6:10 (Pym 117, 10616). -/
def v0_90 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Delta, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Lambda, .Alpha, .Theta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Upsilon],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .SigmaFinal],
    [.Eta, .SigmaFinal],
    [.Epsilon, .Nu, .Epsilon, .Delta, .Epsilon, .Iota, .Xi, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_90_pair : verseCount .Greek v0_90 = 117 ∧ verseTotal .Greek v0_90 = 10616 := ⟨rfl, rfl⟩

/-- Hebrews 6:11 (Pym 89, 10197). -/
def v0_91 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Epsilon, .Nu, .Delta, .Epsilon, .Iota, .Kappa, .Nu, .Upsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Sigma, .Pi, .Omicron, .Upsilon, .Delta, .Eta, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Lambda, .Eta, .Rho, .Omicron, .Phi, .Omicron, .Rho, .Iota, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Tau, .Epsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_91_pair : verseCount .Greek v0_91 = 89 ∧ verseTotal .Greek v0_91 = 10197 := ⟨rfl, rfl⟩

/-- Hebrews 6:12 (Pym 81, 8425). -/
def v0_92 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Nu, .Omega, .Theta, .Rho, .Omicron, .Iota],
    [.Gamma, .Epsilon, .Nu, .Eta, .Sigma, .Theta, .Epsilon],
    [.Mu, .Iota, .Mu, .Eta, .Tau, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_92_pair : verseCount .Greek v0_92 = 81 ∧ verseTotal .Greek v0_92 = 8425 := ⟨rfl, rfl⟩

/-- Hebrews 6:13 (Pym 78, 7310). -/
def v0_93 : VerseOf .Greek := [
    [.Tau, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Tau],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Chi, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Sigma, .Alpha, .Iota],
    [.Omega, .Mu, .Omicron, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Theta],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_93_pair : verseCount .Greek v0_93 = 78 ∧ verseTotal .Greek v0_93 = 7310 := ⟨rfl, rfl⟩

/-- Hebrews 6:14 (Pym 47, 7120). -/
def v0_94 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Iota],
    [.Mu, .Eta, .Nu],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Omega, .Nu],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Omega],
    [.Sigma, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Lambda, .Eta, .Theta, .Upsilon, .Nu, .Omega, .Nu],
    [.Pi, .Lambda, .Eta, .Theta, .Upsilon, .Nu, .Omega],
    [.Sigma, .Epsilon]
  ]
theorem v0_94_pair : verseCount .Greek v0_94 = 47 ∧ verseTotal .Greek v0_94 = 7120 := ⟨rfl, rfl⟩

/-- Hebrews 6:15 (Pym 41, 5181). -/
def v0_95 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Upsilon, .Chi, .Epsilon, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_95_pair : verseCount .Greek v0_95 = 41 ∧ verseTotal .Greek v0_95 = 5181 := ⟨rfl, rfl⟩

/-- Hebrews 6:16 (Pym 82, 8445). -/
def v0_96 : VerseOf .Greek := [
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Mu, .Nu, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Iota, .Lambda, .Omicron, .Gamma, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Beta, .Epsilon, .Beta, .Alpha, .Iota, .Omega, .Sigma, .Iota, .Nu],
    [.Omicron],
    [.Omicron, .Rho, .Kappa, .Omicron, .SigmaFinal]
  ]
theorem v0_96_pair : verseCount .Greek v0_96 = 82 ∧ verseTotal .Greek v0_96 = 8445 := ⟨rfl, rfl⟩

/-- Hebrews 6:17 (Pym 108, 11365). -/
def v0_97 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Omega],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Delta, .Epsilon, .Iota, .Xi, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron],
    [.Alpha, .Mu, .Epsilon, .Tau, .Alpha, .Theta, .Epsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Mu, .Epsilon, .Sigma, .Iota, .Tau, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Omicron, .Rho, .Kappa, .Omega]
  ]
theorem v0_97_pair : verseCount .Greek v0_97 = 108 ∧ verseTotal .Greek v0_97 = 11365 := ⟨rfl, rfl⟩

/-- Hebrews 6:18 (Pym 120, 13733). -/
def v0_98 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Delta, .Upsilon, .Omicron],
    [.Pi, .Rho, .Alpha, .Gamma, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Alpha, .Mu, .Epsilon, .Tau, .Alpha, .Theta, .Epsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Psi, .Epsilon, .Upsilon, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Iota, .Sigma, .Chi, .Upsilon, .Rho, .Alpha, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Nu],
    [.Epsilon, .Chi, .Omega, .Mu, .Epsilon, .Nu],
    [.Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Phi, .Upsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Rho, .Alpha, .Tau, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Omicron, .SigmaFinal]
  ]
theorem v0_98_pair : verseCount .Greek v0_98 = 120 ∧ verseTotal .Greek v0_98 = 13733 := ⟨rfl, rfl⟩

/-- Hebrews 6:19 (Pym 88, 11544). -/
def v0_99 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Omega, .SigmaFinal],
    [.Alpha, .Gamma, .Kappa, .Upsilon, .Rho, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Psi, .Upsilon, .Chi, .Eta, .SigmaFinal],
    [.Alpha, .Sigma, .Phi, .Alpha, .Lambda, .Eta],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Epsilon, .Beta, .Alpha, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Sigma, .Omega, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Pi, .Epsilon, .Tau, .Alpha, .Sigma, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_99_pair : verseCount .Greek v0_99 = 88 ∧ verseTotal .Greek v0_99 = 11544 := ⟨rfl, rfl⟩

/-- Hebrews 6:20 (Pym 86, 9473). -/
def v0_100 : VerseOf .Greek := [
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Delta, .Rho, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Tau, .Alpha, .Xi, .Iota, .Nu],
    [.Mu, .Epsilon, .Lambda, .Chi, .Iota, .Sigma, .Epsilon, .Delta, .Epsilon, .Kappa],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha]
  ]
theorem v0_100_pair : verseCount .Greek v0_100 = 86 ∧ verseTotal .Greek v0_100 = 9473 := ⟨rfl, rfl⟩

/-- Hebrews 7:1 (Pym 123, 16848). -/
def v0_101 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Mu, .Epsilon, .Lambda, .Chi, .Iota, .Sigma, .Epsilon, .Delta, .Epsilon, .Kappa],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Psi, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Omicron],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Nu, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Upsilon, .Pi, .Omicron, .Sigma, .Tau, .Rho, .Epsilon, .Phi, .Omicron, .Nu, .Tau, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Omicron, .Pi, .Eta, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_101_pair : verseCount .Greek v0_101 = 123 ∧ verseTotal .Greek v0_101 = 16848 := ⟨rfl, rfl⟩

/-- Hebrews 7:2 (Pym 120, 11002). -/
def v0_102 : VerseOf .Greek := [
    [.Omega],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Kappa, .Alpha, .Tau, .Eta, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Mu, .Epsilon, .Rho, .Iota, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Rho, .Mu, .Eta, .Nu, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .SigmaFinal]
  ]
theorem v0_102_pair : verseCount .Greek v0_102 = 120 ∧ verseTotal .Greek v0_102 = 11002 := ⟨rfl, rfl⟩

/-- Hebrews 7:3 (Pym 107, 16696). -/
def v0_103 : VerseOf .Greek := [
    [.Alpha, .Pi, .Alpha, .Tau, .Omega, .Rho],
    [.Alpha, .Mu, .Eta, .Tau, .Omega, .Rho],
    [.Alpha, .Gamma, .Epsilon, .Nu, .Epsilon, .Alpha, .Lambda, .Omicron, .Gamma, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Alpha, .Rho, .Chi, .Eta, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Omega, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Alpha, .Phi, .Omega, .Mu, .Omicron, .Iota, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omega],
    [.Upsilon, .Iota, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Delta, .Iota, .Eta, .Nu, .Epsilon, .Kappa, .Epsilon, .SigmaFinal]
  ]
theorem v0_103_pair : verseCount .Greek v0_103 = 107 ∧ verseTotal .Greek v0_103 = 16696 := ⟨rfl, rfl⟩

/-- Hebrews 7:4 (Pym 68, 8683). -/
def v0_104 : VerseOf .Greek := [
    [.Theta, .Epsilon, .Omega, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Pi, .Eta, .Lambda, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omega],
    [.Delta, .Epsilon, .Kappa, .Alpha, .Tau, .Eta, .Nu],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Kappa, .Rho, .Omicron, .Theta, .Iota, .Nu, .Iota, .Omega, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Rho, .Iota, .Alpha, .Rho, .Chi, .Eta, .SigmaFinal]
  ]
theorem v0_104_pair : verseCount .Greek v0_104 = 68 ∧ verseTotal .Greek v0_104 = 8683 := ⟨rfl, rfl⟩

/-- Hebrews 7:5 (Pym 149, 17935). -/
def v0_105 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Iota, .Omega, .Nu],
    [.Lambda, .Epsilon, .Upsilon, .Iota],
    [.Tau, .Eta, .Nu],
    [.Iota, .Epsilon, .Rho, .Alpha, .Tau, .Epsilon, .Iota, .Alpha, .Nu],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta, .Nu],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron, .Delta, .Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota, .Pi, .Epsilon, .Rho],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Omicron, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Sigma, .Phi, .Upsilon, .Omicron, .SigmaFinal],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu]
  ]
theorem v0_105_pair : verseCount .Greek v0_105 = 149 ∧ verseTotal .Greek v0_105 = 17935 := ⟨rfl, rfl⟩

/-- Hebrews 7:6 (Pym 78, 7011). -/
def v0_106 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha, .Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon, .Delta, .Epsilon, .Kappa, .Alpha, .Tau, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Kappa, .Epsilon, .Nu]
  ]
theorem v0_106_pair : verseCount .Greek v0_106 = 78 ∧ verseTotal .Greek v0_106 = 7011 := ⟨rfl, rfl⟩

/-- Hebrews 7:7 (Pym 57, 7288). -/
def v0_107 : VerseOf .Greek := [
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Iota, .Lambda, .Omicron, .Gamma, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Lambda, .Alpha, .Tau, .Tau, .Omicron, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Rho, .Epsilon, .Iota, .Tau, .Tau, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Epsilon, .Iota, .Tau, .Alpha, .Iota]
  ]
theorem v0_107_pair : verseCount .Greek v0_107 = 57 ∧ verseTotal .Greek v0_107 = 7288 := ⟨rfl, rfl⟩

/-- Hebrews 7:8 (Pym 72, 6723). -/
def v0_108 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Delta, .Epsilon],
    [.Mu, .Epsilon, .Nu],
    [.Delta, .Epsilon, .Kappa, .Alpha, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Theta, .Nu, .Eta, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Zeta, .Eta]
  ]
theorem v0_108_pair : verseCount .Greek v0_108 = 72 ∧ verseTotal .Greek v0_108 = 6723 := ⟨rfl, rfl⟩

/-- Hebrews 7:9 (Pym 57, 5206). -/
def v0_109 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Iota, .Nu],
    [.Delta, .Iota],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Upsilon, .Iota],
    [.Omicron],
    [.Delta, .Epsilon, .Kappa, .Alpha, .Tau, .Alpha, .SigmaFinal],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Omega, .Nu],
    [.Delta, .Epsilon, .Delta, .Epsilon, .Kappa, .Alpha, .Tau, .Omega, .Tau, .Alpha, .Iota]
  ]
theorem v0_109_pair : verseCount .Greek v0_109 = 57 ∧ verseTotal .Greek v0_109 = 5206 := ⟨rfl, rfl⟩

/-- Hebrews 7:10 (Pym 53, 7607). -/
def v0_110 : VerseOf .Greek := [
    [.Epsilon, .Tau, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Sigma, .Phi, .Upsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Omicron, .Tau, .Epsilon],
    [.Sigma, .Upsilon, .Nu, .Eta, .Nu, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Mu, .Epsilon, .Lambda, .Chi, .Iota, .Sigma, .Epsilon, .Delta, .Epsilon, .Kappa]
  ]
theorem v0_110_pair : verseCount .Greek v0_110 = 53 ∧ verseTotal .Greek v0_110 = 7607 := ⟨rfl, rfl⟩

/-- Hebrews 7:11 (Pym 155, 15725). -/
def v0_111 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omega, .Sigma, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Lambda, .Epsilon, .Upsilon, .Iota, .Tau, .Iota, .Kappa, .Eta, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omega, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Eta, .Nu],
    [.Omicron],
    [.Lambda, .Alpha, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Nu, .Epsilon, .Nu, .Omicron, .Mu, .Omicron, .Theta, .Epsilon, .Tau, .Eta, .Tau, .Alpha, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Tau, .Iota],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Tau, .Alpha, .Xi, .Iota, .Nu],
    [.Mu, .Epsilon, .Lambda, .Chi, .Iota, .Sigma, .Epsilon, .Delta, .Epsilon, .Kappa],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Nu, .Iota, .Sigma, .Tau, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Tau, .Alpha, .Xi, .Iota, .Nu],
    [.Alpha, .Alpha, .Rho, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v0_111_pair : verseCount .Greek v0_111 = 155 ∧ verseTotal .Greek v0_111 = 15725 := ⟨rfl, rfl⟩

/-- Hebrews 7:12 (Pym 61, 5516). -/
def v0_112 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha, .Tau, .Iota, .Theta, .Epsilon, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omega, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Alpha, .Nu, .Alpha, .Gamma, .Kappa, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha, .Theta, .Epsilon, .Sigma, .Iota, .SigmaFinal],
    [.Gamma, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_112_pair : verseCount .Greek v0_112 = 61 ∧ verseTotal .Greek v0_112 = 5516 := ⟨rfl, rfl⟩

/-- Hebrews 7:13 (Pym 74, 10941). -/
def v0_113 : VerseOf .Greek := [
    [.Epsilon, .Phi],
    [.Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Phi, .Upsilon, .Lambda, .Eta, .SigmaFinal],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Sigma, .Chi, .Eta, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Phi],
    [.Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Sigma, .Chi, .Eta, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omega]
  ]
theorem v0_113_pair : verseCount .Greek v0_113 = 74 ∧ verseTotal .Greek v0_113 = 10941 := ⟨rfl, rfl⟩

/-- Hebrews 7:14 (Pym 82, 8909). -/
def v0_114 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Delta, .Eta, .Lambda, .Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Xi],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha],
    [.Alpha, .Nu, .Alpha, .Tau, .Epsilon, .Tau, .Alpha, .Lambda, .Kappa, .Epsilon, .Nu],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Phi, .Upsilon, .Lambda, .Eta, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Omega, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu]
  ]
theorem v0_114_pair : verseCount .Greek v0_114 = 82 ∧ verseTotal .Greek v0_114 = 8909 := ⟨rfl, rfl⟩

/-- Hebrews 7:15 (Pym 81, 7341). -/
def v0_115 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Tau, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Delta, .Eta, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Mu, .Omicron, .Iota, .Omicron, .Tau, .Eta, .Tau, .Alpha],
    [.Mu, .Epsilon, .Lambda, .Chi, .Iota, .Sigma, .Epsilon, .Delta, .Epsilon, .Kappa],
    [.Alpha, .Nu, .Iota, .Sigma, .Tau, .Alpha, .Tau, .Alpha, .Iota],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v0_115_pair : verseCount .Greek v0_115 = 81 ∧ verseTotal .Greek v0_115 = 7341 := ⟨rfl, rfl⟩

/-- Hebrews 7:16 (Pym 64, 6257). -/
def v0_116 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota, .Nu, .Eta, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Alpha, .Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_116_pair : verseCount .Greek v0_116 = 64 ∧ verseTotal .Greek v0_116 = 6257 := ⟨rfl, rfl⟩

/-- Hebrews 7:17 (Pym 58, 6588). -/
def v0_117 : VerseOf .Greek := [
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Upsilon],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Tau, .Alpha, .Xi, .Iota, .Nu],
    [.Mu, .Epsilon, .Lambda, .Chi, .Iota, .Sigma, .Epsilon, .Delta, .Epsilon, .Kappa]
  ]
theorem v0_117_pair : verseCount .Greek v0_117 = 58 ∧ verseTotal .Greek v0_117 = 6588 := ⟨rfl, rfl⟩

/-- Hebrews 7:18 (Pym 66, 6492). -/
def v0_118 : VerseOf .Greek := [
    [.Alpha, .Theta, .Epsilon, .Tau, .Eta, .Sigma, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Gamma, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Alpha, .Gamma, .Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Omega, .Phi, .Epsilon, .Lambda, .Epsilon, .SigmaFinal]
  ]
theorem v0_118_pair : verseCount .Greek v0_118 = 66 ∧ verseTotal .Greek v0_118 = 6492 := ⟨rfl, rfl⟩

/-- Hebrews 7:19 (Pym 71, 7520). -/
def v0_119 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omega, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Sigma, .Alpha, .Gamma, .Omega, .Gamma, .Eta],
    [.Delta, .Epsilon],
    [.Kappa, .Rho, .Epsilon, .Iota, .Tau, .Tau, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Delta, .Iota],
    [.Eta, .SigmaFinal],
    [.Epsilon, .Gamma, .Gamma, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v0_119_pair : verseCount .Greek v0_119 = 71 ∧ verseTotal .Greek v0_119 = 7520 := ⟨rfl, rfl⟩

/-- Hebrews 7:20 (Pym 70, 8953). -/
def v0_120 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta],
    [.Omicron, .Sigma, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Omicron, .Rho, .Kappa, .Omega, .Mu, .Omicron, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Omicron, .Rho, .Kappa, .Omega, .Mu, .Omicron, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Omicron, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_120_pair : verseCount .Greek v0_120 = 70 ∧ verseTotal .Greek v0_120 = 8953 := ⟨rfl, rfl⟩

/-- Hebrews 7:21 (Pym 91, 10965). -/
def v0_121 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Omicron, .Rho, .Kappa, .Omega, .Mu, .Omicron, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omega, .Mu, .Omicron, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha, .Mu, .Epsilon, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha]
  ]
theorem v0_121_pair : verseCount .Greek v0_121 = 91 ∧ verseTotal .Greek v0_121 = 10965 := ⟨rfl, rfl⟩

/-- Hebrews 7:22 (Pym 48, 4872). -/
def v0_122 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Sigma, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Rho, .Epsilon, .Iota, .Tau, .Tau, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Eta, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu],
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .Omicron, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_122_pair : verseCount .Greek v0_122 = 48 ∧ verseTotal .Greek v0_122 = 4872 := ⟨rfl, rfl⟩

/-- Hebrews 7:23 (Pym 66, 5330). -/
def v0_123 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omega],
    [.Kappa, .Omega, .Lambda, .Upsilon, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Mu, .Epsilon, .Nu, .Epsilon, .Iota, .Nu]
  ]
theorem v0_123_pair : verseCount .Greek v0_123 = 66 ∧ verseTotal .Greek v0_123 = 5330 := ⟨rfl, rfl⟩

/-- Hebrews 7:24 (Pym 56, 6149). -/
def v0_124 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha],
    [.Alpha, .Pi, .Alpha, .Rho, .Alpha, .Beta, .Alpha, .Tau, .Omicron, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Tau, .Eta, .Nu],
    [.Iota, .Epsilon, .Rho, .Omega, .Sigma, .Upsilon, .Nu, .Eta, .Nu]
  ]
theorem v0_124_pair : verseCount .Greek v0_124 = 56 ∧ verseTotal .Greek v0_124 = 6149 := ⟨rfl, rfl⟩

/-- Hebrews 7:25 (Pym 98, 15176). -/
def v0_125 : VerseOf .Greek := [
    [.Omicron, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omega, .Zeta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .Lambda, .Epsilon, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Zeta, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Nu, .Tau, .Upsilon, .Gamma, .Chi, .Alpha, .Nu, .Epsilon, .Iota, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_125_pair : verseCount .Greek v0_125 = 98 ∧ verseTotal .Greek v0_125 = 15176 := ⟨rfl, rfl⟩

/-- Hebrews 7:26 (Pym 112, 15494). -/
def v0_126 : VerseOf .Greek := [
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Eta, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Rho, .Epsilon, .Pi, .Epsilon, .Nu],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Omicron, .Sigma, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Kappa, .Alpha, .Kappa, .Omicron, .SigmaFinal],
    [.Alpha, .Mu, .Iota, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Epsilon, .Chi, .Omega, .Rho, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Psi, .Eta, .Lambda, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_126_pair : verseCount .Greek v0_126 = 112 ∧ verseTotal .Greek v0_126 = 15494 := ⟨rfl, rfl⟩

/-- Hebrews 7:27 (Pym 137, 16573). -/
def v0_127 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Theta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Alpha, .Nu, .Alpha, .Gamma, .Kappa, .Eta, .Nu],
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Omega, .Nu],
    [.Iota, .Delta, .Iota, .Omega, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Omega, .Nu],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Phi, .Epsilon, .Rho, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Phi, .Alpha, .Pi, .Alpha, .Xi],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Epsilon, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha, .SigmaFinal]
  ]
theorem v0_127_pair : verseCount .Greek v0_127 = 137 ∧ verseTotal .Greek v0_127 = 16573 := ⟨rfl, rfl⟩

/-- Hebrews 7:28 (Pym 117, 13432). -/
def v0_128 : VerseOf .Greek := [
    [.Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Tau, .Eta, .Sigma, .Iota, .Nu],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .Alpha, .Nu],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Rho, .Kappa, .Omega, .Mu, .Omicron, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha],
    [.Tau, .Epsilon, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Nu]
  ]
theorem v0_128_pair : verseCount .Greek v0_128 = 117 ∧ verseTotal .Greek v0_128 = 13432 := ⟨rfl, rfl⟩

/-- Hebrews 8:1 (Pym 104, 10671). -/
def v0_129 : VerseOf .Greek := [
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Alpha, .Iota, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Alpha],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Iota, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Delta, .Epsilon, .Xi, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Omega, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_129_pair : verseCount .Greek v0_129 = 104 ∧ verseTotal .Greek v0_129 = 10671 := ⟨rfl, rfl⟩

/-- Hebrews 8:2 (Pym 67, 7987). -/
def v0_130 : VerseOf .Greek := [
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu],
    [.Lambda, .Epsilon, .Iota, .Tau, .Omicron, .Upsilon, .Rho, .Gamma, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Kappa, .Eta, .Nu, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Iota, .Nu, .Eta, .SigmaFinal],
    [.Eta, .Nu],
    [.Epsilon, .Pi, .Eta, .Xi, .Epsilon, .Nu],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal]
  ]
theorem v0_130_pair : verseCount .Greek v0_130 = 67 ∧ verseTotal .Greek v0_130 = 7987 := ⟨rfl, rfl⟩

/-- Hebrews 8:3 (Pym 95, 9576). -/
def v0_131 : VerseOf .Greek := [
    [.Pi, .Alpha, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Phi, .Epsilon, .Rho, .Epsilon, .Iota, .Nu],
    [.Delta, .Omega, .Rho, .Alpha],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Tau, .Alpha, .Tau, .Alpha, .Iota],
    [.Omicron, .Theta, .Epsilon, .Nu],
    [.Alpha, .Nu, .Alpha, .Gamma, .Kappa, .Alpha, .Iota, .Omicron, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Nu, .Epsilon, .Gamma, .Kappa, .Eta]
  ]
theorem v0_131_pair : verseCount .Greek v0_131 = 95 ∧ verseTotal .Greek v0_131 = 9576 := ⟨rfl, rfl⟩

/-- Hebrews 8:4 (Pym 64, 8850). -/
def v0_132 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Eta, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Gamma, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta],
    [.Alpha, .Nu],
    [.Eta, .Nu],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Phi, .Epsilon, .Rho, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Tau, .Alpha],
    [.Delta, .Omega, .Rho, .Alpha]
  ]
theorem v0_132_pair : verseCount .Greek v0_132 = 64 ∧ verseTotal .Greek v0_132 = 8850 := ⟨rfl, rfl⟩

/-- Hebrews 8:5 (Pym 156, 19253). -/
def v0_133 : VerseOf .Greek := [
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron, .Delta, .Epsilon, .Iota, .Gamma, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Kappa, .Iota, .Alpha],
    [.Lambda, .Alpha, .Tau, .Rho, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Epsilon, .Chi, .Rho, .Eta, .Mu, .Alpha, .Tau, .Iota, .Sigma, .Tau, .Alpha, .Iota],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Kappa, .Eta, .Nu, .Eta, .Nu],
    [.Omicron, .Rho, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Phi, .Eta, .Sigma, .Iota, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Upsilon, .Pi, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Epsilon, .Iota, .Chi, .Theta, .Epsilon, .Nu, .Tau, .Alpha],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Rho, .Epsilon, .Iota]
  ]
theorem v0_133_pair : verseCount .Greek v0_133 = 156 ∧ verseTotal .Greek v0_133 = 19253 := ⟨rfl, rfl⟩

/-- Hebrews 8:6 (Pym 113, 12157). -/
def v0_134 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu, .Iota],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Alpha, .Phi, .Omicron, .Rho, .Omega, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Epsilon, .Tau, .Upsilon, .Chi, .Epsilon, .Nu],
    [.Lambda, .Epsilon, .Iota, .Tau, .Omicron, .Upsilon, .Rho, .Gamma, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Sigma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Rho, .Epsilon, .Iota, .Tau, .Tau, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Sigma, .Iota, .Tau, .Eta, .SigmaFinal],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Kappa, .Rho, .Epsilon, .Iota, .Tau, .Tau, .Omicron, .Sigma, .Iota, .Nu],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Nu, .Epsilon, .Nu, .Omicron, .Mu, .Omicron, .Theta, .Epsilon, .Tau, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v0_134_pair : verseCount .Greek v0_134 = 113 ∧ verseTotal .Greek v0_134 = 12157 := ⟨rfl, rfl⟩

/-- Hebrews 8:7 (Pym 53, 5288). -/
def v0_135 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Eta],
    [.Pi, .Rho, .Omega, .Tau, .Eta],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Eta, .Nu],
    [.Alpha, .Mu, .Epsilon, .Mu, .Pi, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Zeta, .Eta, .Tau, .Epsilon, .Iota, .Tau, .Omicron],
    [.Tau, .Omicron, .Pi, .Omicron, .SigmaFinal]
  ]
theorem v0_135_pair : verseCount .Greek v0_135 = 53 ∧ verseTotal .Greek v0_135 = 5288 := ⟨rfl, rfl⟩

/-- Hebrews 8:8 (Pym 115, 9790). -/
def v0_136 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Mu, .Phi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota],
    [.Epsilon, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Omega],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota, .Nu, .Eta, .Nu]
  ]
theorem v0_136_pair : verseCount .Greek v0_136 = 115 ∧ verseTotal .Greek v0_136 = 9790 := ⟨rfl, rfl⟩

/-- Hebrews 8:9 (Pym 168, 18420). -/
def v0_137 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Eta, .Nu],
    [.Eta, .Nu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Tau, .Rho, .Alpha, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Pi, .Iota, .Lambda, .Alpha, .Beta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Xi, .Alpha, .Gamma, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Gamma, .Eta, .SigmaFinal],
    [.Alpha, .Iota, .Gamma, .Upsilon, .Pi, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Nu, .Epsilon, .Mu, .Epsilon, .Iota, .Nu, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Eta],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Eta, .Mu, .Epsilon, .Lambda, .Eta, .Sigma, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal]
  ]
theorem v0_137_pair : verseCount .Greek v0_137 = 168 ∧ verseTotal .Greek v0_137 = 18420 := ⟨rfl, rfl⟩

/-- Hebrews 8:10 (Pym 183, 19314). -/
def v0_138 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Eta],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Eta],
    [.Eta, .Nu],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Omicron, .Iota, .Kappa, .Omega],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Delta, .Iota, .Alpha, .Nu, .Omicron, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Gamma, .Rho, .Alpha, .Psi, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Lambda, .Alpha, .Omicron, .Nu]
  ]
theorem v0_138_pair : verseCount .Greek v0_138 = 183 ∧ verseTotal .Greek v0_138 = 19314 := ⟨rfl, rfl⟩

/-- Hebrews 8:11 (Pym 127, 16445). -/
def v0_139 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Delta, .Iota, .Delta, .Alpha, .Xi, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Tau, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Gamma, .Nu, .Omega, .Theta, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Delta, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Upsilon],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_139_pair : verseCount .Greek v0_139 = 127 ∧ verseTotal .Greek v0_139 = 16445 := ⟨rfl, rfl⟩

/-- Hebrews 8:12 (Pym 63, 10043). -/
def v0_140 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Iota, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Delta, .Iota, .Kappa, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Mu, .Nu, .Eta, .Sigma, .Theta, .Omega],
    [.Epsilon, .Tau, .Iota]
  ]
theorem v0_140_pair : verseCount .Greek v0_140 = 63 ∧ verseTotal .Greek v0_140 = 10043 := ⟨rfl, rfl⟩

/-- Hebrews 8:13 (Pym 77, 7727). -/
def v0_141 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota, .Nu, .Eta, .Nu],
    [.Pi, .Epsilon, .Pi, .Alpha, .Lambda, .Alpha, .Iota, .Omega, .Kappa, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Eta, .Nu],
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Lambda, .Alpha, .Iota, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Eta, .Rho, .Alpha, .Sigma, .Kappa, .Omicron, .Nu],
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .SigmaFinal],
    [.Alpha, .Phi, .Alpha, .Nu, .Iota, .Sigma, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_141_pair : verseCount .Greek v0_141 = 77 ∧ verseTotal .Greek v0_141 = 7727 := ⟨rfl, rfl⟩

/-- Hebrews 9:1 (Pym 51, 5654). -/
def v0_142 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Chi, .Epsilon],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Eta],
    [.Pi, .Rho, .Omega, .Tau, .Eta],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Mu, .Alpha, .Tau, .Alpha],
    [.Lambda, .Alpha, .Tau, .Rho, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron],
    [.Tau, .Epsilon],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Iota, .Kappa, .Omicron, .Nu]
  ]
theorem v0_142_pair : verseCount .Greek v0_142 = 51 ∧ verseTotal .Greek v0_142 = 5654 := ⟨rfl, rfl⟩

/-- Hebrews 9:2 (Pym 84, 8856). -/
def v0_143 : VerseOf .Greek := [
    [.Sigma, .Kappa, .Eta, .Nu, .Eta],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Kappa, .Epsilon, .Upsilon, .Alpha, .Sigma, .Theta, .Eta],
    [.Eta],
    [.Pi, .Rho, .Omega, .Tau, .Eta],
    [.Epsilon, .Nu],
    [.Eta],
    [.Eta],
    [.Tau, .Epsilon],
    [.Lambda, .Upsilon, .Chi, .Nu, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Tau, .Rho, .Alpha, .Pi, .Epsilon, .Zeta, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Pi, .Rho, .Omicron, .Theta, .Epsilon, .Sigma, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Rho, .Tau, .Omega, .Nu],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Gamma, .Iota, .Alpha]
  ]
theorem v0_143_pair : verseCount .Greek v0_143 = 84 ∧ verseTotal .Greek v0_143 = 8856 := ⟨rfl, rfl⟩

/-- Hebrews 9:3 (Pym 50, 3992). -/
def v0_144 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Omicron],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Pi, .Epsilon, .Tau, .Alpha, .Sigma, .Mu, .Alpha],
    [.Sigma, .Kappa, .Eta, .Nu, .Eta],
    [.Eta],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Eta],
    [.Alpha, .Gamma, .Iota, .Alpha],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu]
  ]
theorem v0_144_pair : verseCount .Greek v0_144 = 50 ∧ verseTotal .Greek v0_144 = 3992 := ⟨rfl, rfl⟩

/-- Hebrews 9:4 (Pym 154, 17527). -/
def v0_145 : VerseOf .Greek := [
    [.Chi, .Rho, .Upsilon, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Theta, .Upsilon, .Mu, .Iota, .Alpha, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Iota, .Beta, .Omega, .Tau, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Eta, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Kappa, .Epsilon, .Kappa, .Alpha, .Lambda, .Upsilon, .Mu, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Theta, .Epsilon, .Nu],
    [.Chi, .Rho, .Upsilon, .Sigma, .Iota, .Omega],
    [.Epsilon, .Nu],
    [.Eta],
    [.Sigma, .Tau, .Alpha, .Mu, .Nu, .Omicron, .SigmaFinal],
    [.Chi, .Rho, .Upsilon, .Sigma, .Eta],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Tau, .Omicron],
    [.Mu, .Alpha, .Nu, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Rho, .Alpha, .Beta, .Delta, .Omicron, .SigmaFinal],
    [.Alpha, .Alpha, .Rho, .Omega, .Nu],
    [.Eta],
    [.Beta, .Lambda, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Sigma, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Pi, .Lambda, .Alpha, .Kappa, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Eta, .SigmaFinal]
  ]
theorem v0_145_pair : verseCount .Greek v0_145 = 154 ∧ verseTotal .Greek v0_145 = 17527 := ⟨rfl, rfl⟩

/-- Hebrews 9:5 (Pym 84, 9503). -/
def v0_146 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Epsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Chi, .Epsilon, .Rho, .Omicron, .Upsilon, .Beta, .Iota, .Nu],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Kappa, .Iota, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Iota, .Lambda, .Alpha, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Nu, .Upsilon, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Mu, .Epsilon, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v0_146_pair : verseCount .Greek v0_146 = 84 ∧ verseTotal .Greek v0_146 = 9503 := ⟨rfl, rfl⟩

/-- Hebrews 9:6 (Pym 97, 12353). -/
def v0_147 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Kappa, .Epsilon, .Upsilon, .Alpha, .Sigma, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Eta, .Nu],
    [.Sigma, .Kappa, .Eta, .Nu, .Eta, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Iota, .Alpha, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Lambda, .Alpha, .Tau, .Rho, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Tau, .Epsilon, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_147_pair : verseCount .Greek v0_147 = 97 ∧ verseTotal .Greek v0_147 = 12353 := ⟨rfl, rfl⟩

/-- Hebrews 9:7 (Pym 103, 14994). -/
def v0_148 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Alpha, .Nu],
    [.Alpha, .Pi, .Alpha, .Xi],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Iota, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Phi, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Nu, .Omicron, .Eta, .Mu, .Alpha, .Tau, .Omega, .Nu]
  ]
theorem v0_148_pair : verseCount .Greek v0_148 = 103 ∧ verseTotal .Greek v0_148 = 14994 := ⟨rfl, rfl⟩

/-- Hebrews 9:8 (Pym 96, 15738). -/
def v0_149 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Eta, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Mu, .Eta, .Pi, .Omega],
    [.Pi, .Epsilon, .Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Epsilon, .Tau, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omega, .Tau, .Eta, .SigmaFinal],
    [.Sigma, .Kappa, .Eta, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Sigma, .Tau, .Alpha, .Sigma, .Iota, .Nu]
  ]
theorem v0_149_pair : verseCount .Greek v0_149 = 96 ∧ verseTotal .Greek v0_149 = 15738 := ⟨rfl, rfl⟩

/-- Hebrews 9:9 (Pym 116, 11426). -/
def v0_150 : VerseOf .Greek := [
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Nu, .Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Omicron, .Tau, .Alpha],
    [.Kappa, .Alpha, .Theta],
    [.Eta, .Nu],
    [.Delta, .Omega, .Rho, .Alpha],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Phi, .Epsilon, .Rho, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Delta, .Eta, .Sigma, .Iota, .Nu],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omega, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Tau, .Rho, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Alpha]
  ]
theorem v0_150_pair : verseCount .Greek v0_150 = 116 ∧ verseTotal .Greek v0_150 = 11426 := ⟨rfl, rfl⟩

/-- Hebrews 9:10 (Pym 95, 9527). -/
def v0_151 : VerseOf .Greek := [
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Beta, .Rho, .Omega, .Mu, .Alpha, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Mu, .Alpha, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha, .Phi, .Omicron, .Rho, .Omicron, .Iota, .SigmaFinal],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Mu, .Alpha, .Tau, .Alpha],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Chi, .Rho, .Iota],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Upsilon],
    [.Delta, .Iota, .Omicron, .Rho, .Theta, .Omega, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Alpha]
  ]
theorem v0_151_pair : verseCount .Greek v0_151 = 95 ∧ verseTotal .Greek v0_151 = 9527 := ⟨rfl, rfl⟩

/-- Hebrews 9:11 (Pym 124, 16740). -/
def v0_152 : VerseOf .Greek := [
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omega, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omicron, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Sigma, .Kappa, .Eta, .Nu, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .Pi, .Omicron, .Iota, .Eta, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Tau, .Iota, .Sigma, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_152_pair : verseCount .Greek v0_152 = 124 ∧ verseTotal .Greek v0_152 = 16740 := ⟨rfl, rfl⟩

/-- Hebrews 9:12 (Pym 95, 11248). -/
def v0_153 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Delta, .Iota],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Rho, .Alpha, .Gamma, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Omicron, .Sigma, .Chi, .Omega, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Delta, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Phi, .Alpha, .Pi, .Alpha, .Xi],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Alpha, .Gamma, .Iota, .Alpha],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Alpha, .Nu],
    [.Lambda, .Upsilon, .Tau, .Rho, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Upsilon, .Rho, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_153_pair : verseCount .Greek v0_153 = 95 ∧ verseTotal .Greek v0_153 = 11248 := ⟨rfl, rfl⟩

/-- Hebrews 9:13 (Pym 103, 11816). -/
def v0_154 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Tau, .Rho, .Alpha, .Gamma, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Pi, .Omicron, .Delta, .Omicron, .SigmaFinal],
    [.Delta, .Alpha, .Mu, .Alpha, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Rho, .Alpha, .Nu, .Tau, .Iota, .Zeta, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Epsilon, .Kappa, .Omicron, .Iota, .Nu, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Alpha, .Zeta, .Epsilon, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Omicron, .Tau, .Eta, .Tau, .Alpha]
  ]
theorem v0_154_pair : verseCount .Greek v0_154 = 103 ∧ verseTotal .Greek v0_154 = 11816 := ⟨rfl, rfl⟩

/-- Hebrews 9:14 (Pym 136, 19297). -/
def v0_155 : VerseOf .Greek := [
    [.Pi, .Omicron, .Sigma, .Omega],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Nu, .Epsilon, .Gamma, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Mu, .Omega, .Mu, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Epsilon, .Iota],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Delta, .Eta, .Sigma, .Iota, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Lambda, .Alpha, .Tau, .Rho, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Theta, .Epsilon, .Omega],
    [.Zeta, .Omega, .Nu, .Tau, .Iota]
  ]
theorem v0_155_pair : verseCount .Greek v0_155 = 136 ∧ verseTotal .Greek v0_155 = 19297 := ⟨rfl, rfl⟩

/-- Hebrews 9:15 (Pym 154, 16559). -/
def v0_156 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Nu, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Sigma, .Iota, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Tau, .Rho, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Pi, .Rho, .Omega, .Tau, .Eta],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Eta],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Alpha, .Sigma, .Epsilon, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .Nu],
    [.Lambda, .Alpha, .Beta, .Omega, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Kappa, .Epsilon, .Kappa, .Lambda, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_156_pair : verseCount .Greek v0_156 = 154 ∧ verseTotal .Greek v0_156 = 16559 := ⟨rfl, rfl⟩

/-- Hebrews 9:16 (Pym 48, 3542). -/
def v0_157 : VerseOf .Greek := [
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Eta],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Alpha, .Gamma, .Kappa, .Eta],
    [.Phi, .Epsilon, .Rho, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha, .Theta, .Epsilon, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon]
  ]
theorem v0_157_pair : verseCount .Greek v0_157 = 48 ∧ verseTotal .Greek v0_157 = 3542 := ⟨rfl, rfl⟩

/-- Hebrews 9:17 (Pym 58, 3417). -/
def v0_158 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Eta],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Pi, .Iota],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Iota, .SigmaFinal],
    [.Beta, .Epsilon, .Beta, .Alpha, .Iota, .Alpha],
    [.Epsilon, .Pi, .Epsilon, .Iota],
    [.Mu, .Eta, .Pi, .Omicron, .Tau, .Epsilon],
    [.Iota, .Sigma, .Chi, .Upsilon, .Epsilon, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Zeta, .Eta],
    [.Omicron],
    [.Delta, .Iota, .Alpha, .Theta, .Epsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_158_pair : verseCount .Greek v0_158 = 58 ∧ verseTotal .Greek v0_158 = 3417 := ⟨rfl, rfl⟩

/-- Hebrews 9:18 (Pym 39, 4876). -/
def v0_159 : VerseOf .Greek := [
    [.Omicron, .Theta, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Eta],
    [.Pi, .Rho, .Omega, .Tau, .Eta],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Kappa, .Epsilon, .Kappa, .Alpha, .Iota, .Nu, .Iota, .Sigma, .Tau, .Alpha, .Iota]
  ]
theorem v0_159_pair : verseCount .Greek v0_159 = 39 ∧ verseTotal .Greek v0_159 = 4876 := ⟨rfl, rfl⟩

/-- Hebrews 9:19 (Pym 152, 20514). -/
def v0_160 : VerseOf .Greek := [
    [.Lambda, .Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Sigma, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omega],
    [.Lambda, .Alpha, .Omega],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Mu, .Omicron, .Sigma, .Chi, .Omega, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Kappa, .Kappa, .Iota, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Sigma, .Sigma, .Omega, .Pi, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Epsilon, .Rho, .Alpha, .Nu, .Tau, .Iota, .Sigma, .Epsilon, .Nu]
  ]
theorem v0_160_pair : verseCount .Greek v0_160 = 152 ∧ verseTotal .Greek v0_160 = 20514 := ⟨rfl, rfl⟩

/-- Hebrews 9:20 (Pym 52, 5647). -/
def v0_161 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Eta, .SigmaFinal],
    [.Eta, .SigmaFinal],
    [.Epsilon, .Nu, .Epsilon, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal]
  ]
theorem v0_161_pair : verseCount .Greek v0_161 = 52 ∧ verseTotal .Greek v0_161 = 5647 := ⟨rfl, rfl⟩

/-- Hebrews 9:21 (Pym 66, 7141). -/
def v0_162 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Kappa, .Eta, .Nu, .Eta, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Sigma, .Kappa, .Epsilon, .Upsilon, .Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Lambda, .Epsilon, .Iota, .Tau, .Omicron, .Upsilon, .Rho, .Gamma, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omega],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Iota],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .SigmaFinal],
    [.Epsilon, .Rho, .Alpha, .Nu, .Tau, .Iota, .Sigma, .Epsilon, .Nu]
  ]
theorem v0_162_pair : verseCount .Greek v0_162 = 66 ∧ verseTotal .Greek v0_162 = 7141 := ⟨rfl, rfl⟩

/-- Hebrews 9:22 (Pym 81, 8589). -/
def v0_163 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Chi, .Epsilon, .Delta, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Epsilon, .Kappa, .Chi, .Upsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Gamma, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Phi, .Epsilon, .Sigma, .Iota, .SigmaFinal]
  ]
theorem v0_163_pair : verseCount .Greek v0_163 = 81 ∧ verseTotal .Greek v0_163 = 8589 := ⟨rfl, rfl⟩

/-- Hebrews 9:23 (Pym 104, 11280). -/
def v0_164 : VerseOf .Greek := [
    [.Alpha, .Nu, .Alpha, .Gamma, .Kappa, .Eta],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Alpha],
    [.Mu, .Epsilon, .Nu],
    [.Upsilon, .Pi, .Omicron, .Delta, .Epsilon, .Iota, .Gamma, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Alpha],
    [.Epsilon, .Pi, .Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Iota, .Alpha],
    [.Kappa, .Rho, .Epsilon, .Iota, .Tau, .Tau, .Omicron, .Sigma, .Iota],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v0_164_pair : verseCount .Greek v0_164 = 104 ∧ verseTotal .Greek v0_164 = 11280 := ⟨rfl, rfl⟩

/-- Hebrews 9:24 (Pym 117, 16714). -/
def v0_165 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .Pi, .Omicron, .Iota, .Eta, .Tau, .Alpha],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Alpha, .Gamma, .Iota, .Alpha],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Iota, .Tau, .Upsilon, .Pi, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Iota, .Nu, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Nu, .Upsilon, .Nu],
    [.Epsilon, .Mu, .Phi, .Alpha, .Nu, .Iota, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_165_pair : verseCount .Greek v0_165 = 117 ∧ verseTotal .Greek v0_165 = 16714 := ⟨rfl, rfl⟩

/-- Hebrews 9:25 (Pym 89, 10273). -/
def v0_166 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .Kappa, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Phi, .Epsilon, .Rho, .Eta],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Omicron],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Alpha, .Gamma, .Iota, .Alpha],
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Nu, .Iota, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Tau, .Rho, .Iota, .Omega]
  ]
theorem v0_166_pair : verseCount .Greek v0_166 = 89 ∧ verseTotal .Greek v0_166 = 10273 := ⟨rfl, rfl⟩

/-- Hebrews 9:26 (Pym 123, 13559). -/
def v0_167 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Iota],
    [.Epsilon, .Delta, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .Kappa, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Theta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Nu, .Upsilon, .Nu, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Alpha, .Xi],
    [.Epsilon, .Pi, .Iota],
    [.Sigma, .Upsilon, .Nu, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Theta, .Epsilon, .Tau, .Eta, .Sigma, .Iota, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Tau, .Alpha, .Iota]
  ]
theorem v0_167_pair : verseCount .Greek v0_167 = 123 ∧ verseTotal .Greek v0_167 = 13559 := ⟨rfl, rfl⟩

/-- Hebrews 9:27 (Pym 62, 5301). -/
def v0_168 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta],
    [.Omicron, .Sigma, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Alpha, .Xi],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Epsilon, .Iota, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Rho, .Iota, .Sigma, .Iota, .SigmaFinal]
  ]
theorem v0_168_pair : verseCount .Greek v0_168 = 62 ∧ verseTotal .Greek v0_168 = 5301 := ⟨rfl, rfl⟩

/-- Hebrews 9:28 (Pym 127, 16344). -/
def v0_169 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Alpha, .Xi],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Nu, .Epsilon, .Chi, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Alpha, .Nu, .Epsilon, .Nu, .Epsilon, .Gamma, .Kappa, .Epsilon, .Iota, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Delta, .Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .Nu]
  ]
theorem v0_169_pair : verseCount .Greek v0_169 = 127 ∧ verseTotal .Greek v0_169 = 16344 := ⟨rfl, rfl⟩

/-- Hebrews 10:1 (Pym 162, 22371). -/
def v0_170 : VerseOf .Greek := [
    [.Sigma, .Kappa, .Iota, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Iota, .Kappa, .Omicron, .Nu, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Alpha, .Gamma, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Nu, .Iota, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Phi, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Delta, .Iota, .Eta, .Nu, .Epsilon, .Kappa, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Pi, .Omicron, .Tau, .Epsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omega, .Sigma, .Alpha, .Iota]
  ]
theorem v0_170_pair : verseCount .Greek v0_170 = 162 ∧ verseTotal .Greek v0_170 = 22371 := ⟨rfl, rfl⟩

/-- Hebrews 10:2 (Pym 104, 10446). -/
def v0_171 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu],
    [.Epsilon, .Pi, .Alpha, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Phi, .Epsilon, .Rho, .Omicron, .Mu, .Epsilon, .Nu, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Mu, .Eta, .Delta, .Epsilon, .Mu, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Tau, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Delta, .Eta, .Sigma, .Iota, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Alpha, .Tau, .Rho, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Alpha, .Xi],
    [.Kappa, .Epsilon, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_171_pair : verseCount .Greek v0_171 = 104 ∧ verseTotal .Greek v0_171 = 10446 := ⟨rfl, rfl⟩

/-- Hebrews 10:3 (Pym 39, 4097). -/
def v0_172 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Mu, .Nu, .Eta, .Sigma, .Iota, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Nu, .Iota, .Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_172_pair : verseCount .Greek v0_172 = 39 ∧ verseTotal .Greek v0_172 = 4097 := ⟨rfl, rfl⟩

/-- Hebrews 10:4 (Pym 46, 5298). -/
def v0_173 : VerseOf .Greek := [
    [.Alpha, .Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Rho, .Alpha, .Gamma, .Omega, .Nu],
    [.Alpha, .Phi, .Alpha, .Iota, .Rho, .Epsilon, .Iota, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_173_pair : verseCount .Greek v0_173 = 46 ∧ verseTotal .Greek v0_173 = 5298 := ⟨rfl, rfl⟩

/-- Hebrews 10:5 (Pym 79, 8309). -/
def v0_174 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Phi, .Omicron, .Rho, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Theta, .Epsilon, .Lambda, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Eta, .Rho, .Tau, .Iota, .Sigma, .Omega],
    [.Mu, .Omicron, .Iota]
  ]
theorem v0_174_pair : verseCount .Greek v0_174 = 79 ∧ verseTotal .Greek v0_174 = 8309 := ⟨rfl, rfl⟩

/-- Hebrews 10:6 (Pym 39, 4310). -/
def v0_175 : VerseOf .Greek := [
    [.Omicron, .Lambda, .Omicron, .Kappa, .Alpha, .Upsilon, .Tau, .Omega, .Mu, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Eta, .Sigma, .Alpha, .SigmaFinal]
  ]
theorem v0_175_pair : verseCount .Greek v0_175 = 39 ∧ verseTotal .Greek v0_175 = 4310 := ⟨rfl, rfl⟩

/-- Hebrews 10:7 (Pym 76, 7210). -/
def v0_176 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Eta, .Kappa, .Omega],
    [.Epsilon, .Nu],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Iota, .Delta, .Iota],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_176_pair : verseCount .Greek v0_176 = 76 ∧ verseTotal .Greek v0_176 = 7210 := ⟨rfl, rfl⟩

/-- Hebrews 10:8 (Pym 116, 12761). -/
def v0_177 : VerseOf .Greek := [
    [.Alpha, .Nu, .Omega, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Phi, .Omicron, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Lambda, .Omicron, .Kappa, .Alpha, .Upsilon, .Tau, .Omega, .Mu, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Theta, .Epsilon, .Lambda, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Phi, .Epsilon, .Rho, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_177_pair : verseCount .Greek v0_177 = 116 ∧ verseTotal .Greek v0_177 = 12761 := ⟨rfl, rfl⟩

/-- Hebrews 10:9 (Pym 72, 8495). -/
def v0_178 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Iota, .Rho, .Eta, .Kappa, .Epsilon, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Eta, .Kappa, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Alpha, .Iota, .Rho, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Omicron],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Sigma, .Tau, .Eta, .Sigma, .Eta]
  ]
theorem v0_178_pair : verseCount .Greek v0_178 = 72 ∧ verseTotal .Greek v0_178 = 8495 := ⟨rfl, rfl⟩

/-- Hebrews 10:10 (Pym 69, 9195). -/
def v0_179 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Omega],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Iota],
    [.Eta, .Gamma, .Iota, .Alpha, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Phi, .Omicron, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Phi, .Alpha, .Pi, .Alpha, .Xi]
  ]
theorem v0_179_pair : verseCount .Greek v0_179 = 69 ∧ verseTotal .Greek v0_179 = 9195 := ⟨rfl, rfl⟩

/-- Hebrews 10:11 (Pym 115, 11591). -/
def v0_180 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Theta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Lambda, .Epsilon, .Iota, .Tau, .Omicron, .Upsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .Kappa, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Phi, .Epsilon, .Rho, .Omega, .Nu],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Pi, .Omicron, .Tau, .Epsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Nu, .Tau, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Lambda, .Epsilon, .Iota, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_180_pair : verseCount .Greek v0_180 = 115 ∧ verseTotal .Greek v0_180 = 11591 := ⟨rfl, rfl⟩

/-- Hebrews 10:12 (Pym 75, 7017). -/
def v0_181 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Mu, .Iota, .Alpha, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha, .SigmaFinal],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Delta, .Iota, .Eta, .Nu, .Epsilon, .Kappa, .Epsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Iota, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Delta, .Epsilon, .Xi, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_181_pair : verseCount .Greek v0_181 = 75 ∧ verseTotal .Greek v0_181 = 7017 := ⟨rfl, rfl⟩

/-- Hebrews 10:13 (Pym 64, 10332). -/
def v0_182 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Delta, .Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Epsilon, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Epsilon, .Chi, .Theta, .Rho, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Omicron, .Pi, .Omicron, .Delta, .Iota, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Delta, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_182_pair : verseCount .Greek v0_182 = 64 ∧ verseTotal .Greek v0_182 = 10332 := ⟨rfl, rfl⟩

/-- Hebrews 10:14 (Pym 54, 5520). -/
def v0_183 : VerseOf .Greek := [
    [.Mu, .Iota, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Rho, .Omicron, .Sigma, .Phi, .Omicron, .Rho, .Alpha],
    [.Tau, .Epsilon, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omega, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Delta, .Iota, .Eta, .Nu, .Epsilon, .Kappa, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_183_pair : verseCount .Greek v0_183 = 54 ∧ verseTotal .Greek v0_183 = 5520 := ⟨rfl, rfl⟩

/-- Hebrews 10:15 (Pym 50, 3583). -/
def v0_184 : VerseOf .Greek := [
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Eta, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron],
    [.Epsilon, .Iota, .Rho, .Eta, .Kappa, .Epsilon, .Nu, .Alpha, .Iota]
  ]
theorem v0_184_pair : verseCount .Greek v0_184 = 50 ∧ verseTotal .Greek v0_184 = 3583 := ⟨rfl, rfl⟩

/-- Hebrews 10:16 (Pym 131, 14665). -/
def v0_185 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Eta],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Eta],
    [.Eta, .Nu],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Delta, .Iota, .Alpha, .Nu, .Omicron, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Gamma, .Rho, .Alpha, .Psi, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_185_pair : verseCount .Greek v0_185 = 131 ∧ verseTotal .Greek v0_185 = 14665 := ⟨rfl, rfl⟩

/-- Hebrews 10:17 (Pym 55, 9256). -/
def v0_186 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Omicron, .Mu, .Iota, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Mu, .Nu, .Eta, .Sigma, .Theta, .Eta, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Epsilon, .Tau, .Iota]
  ]
theorem v0_186_pair : verseCount .Greek v0_186 = 55 ∧ verseTotal .Greek v0_186 = 9256 := ⟨rfl, rfl⟩

/-- Hebrews 10:18 (Pym 44, 6239). -/
def v0_187 : VerseOf .Greek := [
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Alpha, .Phi, .Epsilon, .Sigma, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Phi, .Omicron, .Rho, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_187_pair : verseCount .Greek v0_187 = 44 ∧ verseTotal .Greek v0_187 = 6239 := ⟨rfl, rfl⟩

/-- Hebrews 10:19 (Pym 62, 8121). -/
def v0_188 : VerseOf .Greek := [
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Iota, .Sigma, .Omicron, .Delta, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_188_pair : verseCount .Greek v0_188 = 62 ∧ verseTotal .Greek v0_188 = 8121 := ⟨rfl, rfl⟩

/-- Hebrews 10:20 (Pym 81, 9435). -/
def v0_189 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Alpha, .Iota, .Nu, .Iota, .Sigma, .Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Phi, .Alpha, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Zeta, .Omega, .Sigma, .Alpha, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Pi, .Epsilon, .Tau, .Alpha, .Sigma, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_189_pair : verseCount .Greek v0_189 = 81 ∧ verseTotal .Greek v0_189 = 9435 := ⟨rfl, rfl⟩

/-- Hebrews 10:21 (Pym 31, 2240). -/
def v0_190 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Alpha],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_190_pair : verseCount .Greek v0_190 = 31 ∧ verseTotal .Greek v0_190 = 2240 := ⟨rfl, rfl⟩

/-- Hebrews 10:22 (Pym 125, 13945). -/
def v0_191 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Rho, .Chi, .Omega, .Mu, .Epsilon, .Theta, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Alpha, .Lambda, .Eta, .Theta, .Iota, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Lambda, .Eta, .Rho, .Omicron, .Phi, .Omicron, .Rho, .Iota, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Rho, .Epsilon, .Rho, .Alpha, .Nu, .Tau, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Delta, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Lambda, .Omicron, .Upsilon, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Upsilon, .Delta, .Alpha, .Tau, .Iota],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Omega]
  ]
theorem v0_191_pair : verseCount .Greek v0_191 = 125 ∧ verseTotal .Greek v0_191 = 13945 := ⟨rfl, rfl⟩

/-- Hebrews 10:23 (Pym 61, 5086). -/
def v0_192 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Epsilon, .Chi, .Omega, .Mu, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Iota, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Alpha, .Kappa, .Lambda, .Iota, .Nu, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_192_pair : verseCount .Greek v0_192 = 61 ∧ verseTotal .Greek v0_192 = 5086 := ⟨rfl, rfl⟩

/-- Hebrews 10:24 (Pym 53, 5606). -/
def v0_193 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Nu, .Omicron, .Omega, .Mu, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Omicron, .Xi, .Upsilon, .Sigma, .Mu, .Omicron, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Lambda, .Omega, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu]
  ]
theorem v0_193_pair : verseCount .Greek v0_193 = 53 ∧ verseTotal .Greek v0_193 = 5606 := ⟨rfl, rfl⟩

/-- Hebrews 10:25 (Pym 114, 13056). -/
def v0_194 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Epsilon, .Gamma, .Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Epsilon, .Iota, .Pi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Theta, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .Sigma, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Sigma, .Omicron, .Upsilon, .Tau, .Omega],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Omicron, .Sigma, .Omega],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Gamma, .Gamma, .Iota, .Zeta, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu]
  ]
theorem v0_194_pair : verseCount .Greek v0_194 = 114 ∧ verseTotal .Greek v0_194 = 13056 := ⟨rfl, rfl⟩

/-- Hebrews 10:26 (Pym 96, 11136). -/
def v0_195 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Omicron, .Upsilon, .Sigma, .Iota, .Omega, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Alpha, .Nu, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Iota, .Pi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha]
  ]
theorem v0_195_pair : verseCount .Greek v0_195 = 96 ∧ verseTotal .Greek v0_195 = 11136 := ⟨rfl, rfl⟩

/-- Hebrews 10:27 (Pym 68, 8055). -/
def v0_196 : VerseOf .Greek := [
    [.Phi, .Omicron, .Beta, .Epsilon, .Rho, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Delta, .Omicron, .Chi, .Eta],
    [.Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Upsilon, .Rho, .Omicron, .SigmaFinal],
    [.Zeta, .Eta, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Theta, .Iota, .Epsilon, .Iota, .Nu],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Nu, .Alpha, .Nu, .Tau, .Iota, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_196_pair : verseCount .Greek v0_196 = 68 ∧ verseTotal .Greek v0_196 = 8055 := ⟨rfl, rfl⟩

/-- Hebrews 10:28 (Pym 70, 10060). -/
def v0_197 : VerseOf .Greek := [
    [.Alpha, .Theta, .Epsilon, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Tau, .Iota, .Rho, .Mu, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Delta, .Upsilon, .Sigma, .Iota, .Nu],
    [.Eta],
    [.Tau, .Rho, .Iota, .Sigma, .Iota, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron, .Theta, .Nu, .Eta, .Sigma, .Kappa, .Epsilon, .Iota]
  ]
theorem v0_197_pair : verseCount .Greek v0_197 = 70 ∧ verseTotal .Greek v0_197 = 10060 := ⟨rfl, rfl⟩

/-- Hebrews 10:29 (Pym 140, 15824). -/
def v0_198 : VerseOf .Greek := [
    [.Pi, .Omicron, .Sigma, .Omega],
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Xi, .Iota, .Omega, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Iota, .Mu, .Omega, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Pi, .Alpha, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Eta, .SigmaFinal],
    [.Kappa, .Omicron, .Iota, .Nu, .Omicron, .Nu],
    [.Eta, .Gamma, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omega],
    [.Eta, .Gamma, .Iota, .Alpha, .Sigma, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu, .Upsilon, .Beta, .Rho, .Iota, .Sigma, .Alpha, .SigmaFinal]
  ]
theorem v0_198_pair : verseCount .Greek v0_198 = 140 ∧ verseTotal .Greek v0_198 = 15824 := ⟨rfl, rfl⟩

/-- Hebrews 10:30 (Pym 78, 7875). -/
def v0_199 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Epsilon, .Kappa, .Delta, .Iota, .Kappa, .Eta, .Sigma, .Iota, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Alpha, .Nu, .Tau, .Alpha, .Pi, .Omicron, .Delta, .Omega, .Sigma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_199_pair : verseCount .Greek v0_199 = 78 ∧ verseTotal .Greek v0_199 = 7875 := ⟨rfl, rfl⟩

/-- Hebrews 10:31 (Pym 36, 4604). -/
def v0_200 : VerseOf .Greek := [
    [.Phi, .Omicron, .Beta, .Epsilon, .Rho, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Mu, .Pi, .Epsilon, .Sigma, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Zeta, .Omega, .Nu, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_200_pair : verseCount .Greek v0_200 = 36 ∧ verseTotal .Greek v0_200 = 4604 := ⟨rfl, rfl⟩

/-- Hebrews 10:32 (Pym 81, 7684). -/
def v0_201 : VerseOf .Greek := [
    [.Alpha, .Nu, .Alpha, .Mu, .Iota, .Mu, .Nu, .Eta, .Sigma, .Kappa, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Delta, .Epsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Iota, .SigmaFinal],
    [.Phi, .Omega, .Tau, .Iota, .Sigma, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta, .Nu],
    [.Alpha, .Theta, .Lambda, .Eta, .Sigma, .Iota, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Mu, .Epsilon, .Iota, .Nu, .Alpha, .Tau, .Epsilon],
    [.Pi, .Alpha, .Theta, .Eta, .Mu, .Alpha, .Tau, .Omega, .Nu]
  ]
theorem v0_201_pair : verseCount .Greek v0_201 = 81 ∧ verseTotal .Greek v0_201 = 7684 := ⟨rfl, rfl⟩

/-- Hebrews 10:33 (Pym 92, 11887). -/
def v0_202 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Nu, .Epsilon, .Iota, .Delta, .Iota, .Sigma, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Lambda, .Iota, .Psi, .Epsilon, .Sigma, .Iota, .Nu],
    [.Theta, .Epsilon, .Alpha, .Tau, .Rho, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Omicron, .Iota],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Rho, .Epsilon, .Phi, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Gamma, .Epsilon, .Nu, .Eta, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_202_pair : verseCount .Greek v0_202 = 92 ∧ verseTotal .Greek v0_202 = 11887 := ⟨rfl, rfl⟩

/-- Hebrews 10:34 (Pym 131, 16181). -/
def v0_203 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon, .Sigma, .Mu, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Pi, .Alpha, .Theta, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Rho, .Pi, .Alpha, .Gamma, .Eta, .Nu],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Chi, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Delta, .Epsilon, .Xi, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Rho, .Epsilon, .Iota, .Tau, .Tau, .Omicron, .Nu, .Alpha],
    [.Upsilon, .Pi, .Alpha, .Rho, .Xi, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu]
  ]
theorem v0_203_pair : verseCount .Greek v0_203 = 131 ∧ verseTotal .Greek v0_203 = 16181 := ⟨rfl, rfl⟩

/-- Hebrews 10:35 (Pym 58, 5283). -/
def v0_204 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Alpha, .Pi, .Omicron, .Beta, .Alpha, .Lambda, .Eta, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .Nu],
    [.Mu, .Iota, .Sigma, .Theta, .Alpha, .Pi, .Omicron, .Delta, .Omicron, .Sigma, .Iota, .Alpha, .Nu]
  ]
theorem v0_204_pair : verseCount .Greek v0_204 = 58 ∧ verseTotal .Greek v0_204 = 5283 := ⟨rfl, rfl⟩

/-- Hebrews 10:36 (Pym 72, 6513). -/
def v0_205 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Omicron, .Mu, .Iota, .Sigma, .Eta, .Sigma, .Theta, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .Nu]
  ]
theorem v0_205_pair : verseCount .Greek v0_205 = 72 ∧ verseTotal .Greek v0_205 = 6513 := ⟨rfl, rfl⟩

/-- Hebrews 10:37 (Pym 47, 4328). -/
def v0_206 : VerseOf .Greek := [
    [.Epsilon, .Tau, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Nu],
    [.Omicron, .Sigma, .Omicron, .Nu],
    [.Omicron, .Sigma, .Omicron, .Nu],
    [.Omicron],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Eta, .Xi, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Chi, .Rho, .Omicron, .Nu, .Iota, .Sigma, .Epsilon, .Iota]
  ]
theorem v0_206_pair : verseCount .Greek v0_206 = 47 ∧ verseTotal .Greek v0_206 = 4328 := ⟨rfl, rfl⟩

/-- Hebrews 10:38 (Pym 71, 9342). -/
def v0_207 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Kappa],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Zeta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Upsilon, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Eta, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Epsilon, .Iota],
    [.Eta],
    [.Psi, .Upsilon, .Chi, .Eta],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_207_pair : verseCount .Greek v0_207 = 71 ∧ verseTotal .Greek v0_207 = 9342 := ⟨rfl, rfl⟩

/-- Hebrews 10:39 (Pym 65, 8015). -/
def v0_208 : VerseOf .Greek := [
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Upsilon, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omega, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Iota, .Nu],
    [.Psi, .Upsilon, .Chi, .Eta, .SigmaFinal]
  ]
theorem v0_208_pair : verseCount .Greek v0_208 = 65 ∧ verseTotal .Greek v0_208 = 8015 := ⟨rfl, rfl⟩

/-- Hebrews 11:1 (Pym 61, 7872). -/
def v0_209 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Lambda, .Pi, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Upsilon, .Pi, .Omicron, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Alpha, .Gamma, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Chi, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu]
  ]
theorem v0_209_pair : verseCount .Greek v0_209 = 61 ∧ verseTotal .Greek v0_209 = 7872 := ⟨rfl, rfl⟩

/-- Hebrews 11:2 (Pym 36, 3742). -/
def v0_210 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota]
  ]
theorem v0_210_pair : verseCount .Greek v0_210 = 36 ∧ verseTotal .Greek v0_210 = 3742 := ⟨rfl, rfl⟩

/-- Hebrews 11:3 (Pym 84, 8427). -/
def v0_211 : VerseOf .Greek := [
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Nu, .Omicron, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Tau, .Eta, .Rho, .Tau, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Iota],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Eta],
    [.Epsilon, .Kappa],
    [.Phi, .Alpha, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu, .Alpha, .Iota]
  ]
theorem v0_211_pair : verseCount .Greek v0_211 = 84 ∧ verseTotal .Greek v0_211 = 8427 := ⟨rfl, rfl⟩

/-- Hebrews 11:4 (Pym 136, 14632). -/
def v0_212 : VerseOf .Greek := [
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu, .Alpha],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Alpha, .Beta, .Epsilon, .Lambda],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Nu, .Epsilon, .Gamma, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Delta, .Iota],
    [.Eta, .SigmaFinal],
    [.Epsilon, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Theta, .Eta],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Omega, .Rho, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Omega, .Nu],
    [.Epsilon, .Tau, .Iota],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota]
  ]
theorem v0_212_pair : verseCount .Greek v0_212 = 136 ∧ verseTotal .Greek v0_212 = 14632 := ⟨rfl, rfl⟩

/-- Hebrews 11:5 (Pym 123, 15086). -/
def v0_213 : VerseOf .Greek := [
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Epsilon, .Nu, .Omega, .Chi],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Tau, .Epsilon, .Theta, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Chi],
    [.Eta, .Upsilon, .Rho, .Iota, .Sigma, .Kappa, .Epsilon, .Tau, .Omicron],
    [.Delta, .Iota, .Omicron, .Tau, .Iota],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Theta, .Eta, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha, .Theta, .Epsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Mu, .Epsilon, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Nu, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v0_213_pair : verseCount .Greek v0_213 = 123 ∧ verseTotal .Greek v0_213 = 15086 := ⟨rfl, rfl⟩

/-- Hebrews 11:6 (Pym 118, 15341). -/
def v0_214 : VerseOf .Greek := [
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Mu, .Iota, .Sigma, .Theta, .Alpha, .Pi, .Omicron, .Delta, .Omicron, .Tau, .Eta, .SigmaFinal],
    [.Gamma, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_214_pair : verseCount .Greek v0_214 = 118 ∧ verseTotal .Greek v0_214 = 15341 := ⟨rfl, rfl⟩

/-- Hebrews 11:7 (Pym 164, 18914). -/
def v0_215 : VerseOf .Greek := [
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Chi, .Rho, .Eta, .Mu, .Alpha, .Tau, .Iota, .Sigma, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Nu, .Omega, .Epsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omega, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon, .Pi, .Omega],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Epsilon, .Upsilon, .Lambda, .Alpha, .Beta, .Eta, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Kappa, .Epsilon, .Upsilon, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Iota, .Beta, .Omega, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota],
    [.Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Kappa, .Rho, .Iota, .Nu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Omicron, .SigmaFinal]
  ]
theorem v0_215_pair : verseCount .Greek v0_215 = 164 ∧ verseTotal .Greek v0_215 = 18914 := ⟨rfl, rfl⟩

/-- Hebrews 11:8 (Pym 112, 7747). -/
def v0_216 : VerseOf .Greek := [
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Upsilon, .Pi, .Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Omicron, .Nu],
    [.Eta, .Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Nu],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_216_pair : verseCount .Greek v0_216 = 112 ∧ verseTotal .Greek v0_216 = 7747 := ⟨rfl, rfl⟩

/-- Hebrews 11:9 (Pym 118, 12653). -/
def v0_217 : VerseOf .Greek := [
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Pi, .Alpha, .Rho, .Omega, .Kappa, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Eta, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Tau, .Rho, .Iota, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Sigma, .Kappa, .Eta, .Nu, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Iota, .Sigma, .Alpha, .Alpha, .Kappa],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Omega, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_217_pair : verseCount .Greek v0_217 = 118 ∧ verseTotal .Greek v0_217 = 12653 := ⟨rfl, rfl⟩

/-- Hebrews 11:10 (Pym 68, 7792). -/
def v0_218 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Epsilon, .Delta, .Epsilon, .Chi, .Epsilon, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Theta, .Epsilon, .Mu, .Epsilon, .Lambda, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Eta, .SigmaFinal],
    [.Tau, .Epsilon, .Chi, .Nu, .Iota, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Eta, .Mu, .Iota, .Omicron, .Upsilon, .Rho, .Gamma, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal]
  ]
theorem v0_218_pair : verseCount .Greek v0_218 = 68 ∧ verseTotal .Greek v0_218 = 7792 := ⟨rfl, rfl⟩

/-- Hebrews 11:11 (Pym 106, 7004). -/
def v0_219 : VerseOf .Greek := [
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Sigma, .Alpha, .Rho, .Rho, .Alpha],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Nu],
    [.Eta, .Lambda, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Eta, .Gamma, .Eta, .Sigma, .Alpha, .Tau, .Omicron],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Nu]
  ]
theorem v0_219_pair : verseCount .Greek v0_219 = 106 ∧ verseTotal .Greek v0_219 = 7004 := ⟨rfl, rfl⟩

/-- Hebrews 11:12 (Pym 120, 13813). -/
def v0_220 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Nu, .Epsilon, .Nu, .Epsilon, .Kappa, .Rho, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Tau, .Alpha],
    [.Alpha, .Sigma, .Tau, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Tau, .Omega],
    [.Pi, .Lambda, .Eta, .Theta, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Eta],
    [.Alpha, .Mu, .Mu, .Omicron, .SigmaFinal],
    [.Eta],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron],
    [.Chi, .Epsilon, .Iota, .Lambda, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Eta],
    [.Alpha, .Nu, .Alpha, .Rho, .Iota, .Theta, .Mu, .Eta, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_220_pair : verseCount .Greek v0_220 = 120 ∧ verseTotal .Greek v0_220 = 13813 := ⟨rfl, rfl⟩

/-- Hebrews 11:13 (Pym 142, 10956). -/
def v0_221 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Lambda, .Alpha, .Beta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Omicron, .Rho, .Rho, .Omega, .Theta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Alpha, .SigmaFinal],
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Xi, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Pi, .Iota, .Delta, .Eta, .Mu, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_221_pair : verseCount .Greek v0_221 = 142 ∧ verseTotal .Greek v0_221 = 10956 := ⟨rfl, rfl⟩

/-- Hebrews 11:14 (Pym 53, 5288). -/
def v0_222 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Iota, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Mu, .Phi, .Alpha, .Nu, .Iota, .Zeta, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Tau, .Rho, .Iota, .Delta, .Alpha],
    [.Epsilon, .Pi, .Iota, .Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_222_pair : verseCount .Greek v0_222 = 53 ∧ verseTotal .Greek v0_222 = 5288 := ⟨rfl, rfl⟩

/-- Hebrews 11:15 (Pym 62, 4733). -/
def v0_223 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta, .SigmaFinal],
    [.Mu, .Nu, .Eta, .Mu, .Omicron, .Nu, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Phi],
    [.Eta, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Beta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .Chi, .Omicron, .Nu],
    [.Alpha, .Nu],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Nu],
    [.Alpha, .Nu, .Alpha, .Kappa, .Alpha, .Mu, .Psi, .Alpha, .Iota]
  ]
theorem v0_223_pair : verseCount .Greek v0_223 = 62 ∧ verseTotal .Greek v0_223 = 4733 := ⟨rfl, rfl⟩

/-- Hebrews 11:16 (Pym 116, 13250). -/
def v0_224 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Rho, .Epsilon, .Iota, .Tau, .Tau, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Rho, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Pi, .Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Iota, .Omicron, .Upsilon],
    [.Delta, .Iota, .Omicron],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Eta, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu]
  ]
theorem v0_224_pair : verseCount .Greek v0_224 = 116 ∧ verseTotal .Greek v0_224 = 13250 := ⟨rfl, rfl⟩

/-- Hebrews 11:17 (Pym 94, 6586). -/
def v0_225 : VerseOf .Greek := [
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Nu, .Eta, .Nu, .Omicron, .Chi, .Epsilon, .Nu],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Sigma, .Alpha, .Alpha, .Kappa],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Omicron, .Nu, .Omicron, .Gamma, .Epsilon, .Nu, .Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Phi, .Epsilon, .Rho, .Epsilon, .Nu],
    [.Omicron],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Delta, .Epsilon, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_225_pair : verseCount .Greek v0_225 = 94 ∧ verseTotal .Greek v0_225 = 6586 := ⟨rfl, rfl⟩

/-- Hebrews 11:18 (Pym 42, 2625). -/
def v0_226 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Theta, .Eta],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Iota, .Sigma, .Alpha, .Alpha, .Kappa],
    [.Kappa, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha]
  ]
theorem v0_226_pair : verseCount .Greek v0_226 = 42 ∧ verseTotal .Greek v0_226 = 2625 := ⟨rfl, rfl⟩

/-- Hebrews 11:19 (Pym 76, 5756). -/
def v0_227 : VerseOf .Greek := [
    [.Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Iota, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron, .Theta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta],
    [.Epsilon, .Kappa, .Omicron, .Mu, .Iota, .Sigma, .Alpha, .Tau, .Omicron]
  ]
theorem v0_227_pair : verseCount .Greek v0_227 = 76 ∧ verseTotal .Greek v0_227 = 5756 := ⟨rfl, rfl⟩

/-- Hebrews 11:20 (Pym 54, 5522). -/
def v0_228 : VerseOf .Greek := [
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Epsilon, .Nu],
    [.Iota, .Sigma, .Alpha, .Alpha, .Kappa],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Eta, .Sigma, .Alpha, .Upsilon]
  ]
theorem v0_228_pair : verseCount .Greek v0_228 = 54 ∧ verseTotal .Greek v0_228 = 5522 := ⟨rfl, rfl⟩

/-- Hebrews 11:21 (Pym 88, 12252). -/
def v0_229 : VerseOf .Greek := [
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta],
    [.Alpha, .Pi, .Omicron, .Theta, .Nu, .Eta, .Sigma, .Kappa, .Omega, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Iota, .Omega, .Nu],
    [.Iota, .Omega, .Sigma, .Eta, .Phi],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Kappa, .Rho, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Rho, .Alpha, .Beta, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_229_pair : verseCount .Greek v0_229 = 88 ∧ verseTotal .Greek v0_229 = 12252 := ⟨rfl, rfl⟩

/-- Hebrews 11:22 (Pym 88, 13755). -/
def v0_230 : VerseOf .Greek := [
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Iota, .Omega, .Sigma, .Eta, .Phi],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Xi, .Omicron, .Delta, .Omicron, .Upsilon],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Iota, .Omega, .Nu],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Epsilon, .Mu, .Nu, .Eta, .Mu, .Omicron, .Nu, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Sigma, .Tau, .Epsilon, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Epsilon, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Tau, .Omicron]
  ]
theorem v0_230_pair : verseCount .Greek v0_230 = 88 ∧ verseTotal .Greek v0_230 = 13755 := ⟨rfl, rfl⟩

/-- Hebrews 11:23 (Pym 116, 13849). -/
def v0_231 : VerseOf .Greek := [
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Nu, .Eta, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Rho, .Upsilon, .Beta, .Eta],
    [.Tau, .Rho, .Iota, .Mu, .Eta, .Nu, .Omicron, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Alpha, .Sigma, .Tau, .Epsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Phi, .Omicron, .Beta, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Delta, .Iota, .Alpha, .Tau, .Alpha, .Gamma, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_231_pair : verseCount .Greek v0_231 = 116 ∧ verseTotal .Greek v0_231 = 13849 := ⟨rfl, rfl⟩

/-- Hebrews 11:24 (Pym 59, 7160). -/
def v0_232 : VerseOf .Greek := [
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Eta, .Rho, .Nu, .Eta, .Sigma, .Alpha, .Tau, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Theta, .Upsilon, .Gamma, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Phi, .Alpha, .Rho, .Alpha, .Omega]
  ]
theorem v0_232_pair : verseCount .Greek v0_232 = 59 ∧ verseTotal .Greek v0_232 = 7160 := ⟨rfl, rfl⟩

/-- Hebrews 11:25 (Pym 74, 8699). -/
def v0_233 : VerseOf .Greek := [
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Alpha, .Kappa, .Omicron, .Upsilon, .Chi, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Lambda, .Alpha, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Iota, .Rho, .Omicron, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Lambda, .Alpha, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_233_pair : verseCount .Greek v0_233 = 74 ∧ verseTotal .Greek v0_233 = 8699 := ⟨rfl, rfl⟩

/-- Hebrews 11:26 (Pym 97, 10809). -/
def v0_234 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Iota, .Zeta, .Omicron, .Nu, .Alpha],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Eta, .Gamma, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Iota, .Gamma, .Upsilon, .Pi, .Tau, .Omicron, .Upsilon],
    [.Theta, .Eta, .Sigma, .Alpha, .Upsilon, .Rho, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Nu, .Epsilon, .Iota, .Delta, .Iota, .Sigma, .Mu, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Epsilon, .Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Mu, .Iota, .Sigma, .Theta, .Alpha, .Pi, .Omicron, .Delta, .Omicron, .Sigma, .Iota, .Alpha, .Nu]
  ]
theorem v0_234_pair : verseCount .Greek v0_234 = 97 ∧ verseTotal .Greek v0_234 = 10809 := ⟨rfl, rfl⟩

/-- Hebrews 11:27 (Pym 82, 9809). -/
def v0_235 : VerseOf .Greek := [
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Lambda, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Iota, .Gamma, .Upsilon, .Pi, .Tau, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Phi, .Omicron, .Beta, .Eta, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Upsilon, .Mu, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Omicron, .Rho, .Alpha, .Tau, .Omicron, .Nu],
    [.Omega, .SigmaFinal],
    [.Omicron, .Rho, .Omega, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Rho, .Tau, .Epsilon, .Rho, .Eta, .Sigma, .Epsilon, .Nu]
  ]
theorem v0_235_pair : verseCount .Greek v0_235 = 82 ∧ verseTotal .Greek v0_235 = 9809 := ⟨rfl, rfl⟩

/-- Hebrews 11:28 (Pym 82, 11012). -/
def v0_236 : VerseOf .Greek := [
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Eta, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Sigma, .Chi, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Chi, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Omicron],
    [.Omicron, .Lambda, .Omicron, .Theta, .Rho, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Tau, .Omicron, .Kappa, .Alpha],
    [.Theta, .Iota, .Gamma, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_236_pair : verseCount .Greek v0_236 = 82 ∧ verseTotal .Greek v0_236 = 11012 := ⟨rfl, rfl⟩

/-- Hebrews 11:29 (Pym 83, 6815). -/
def v0_237 : VerseOf .Greek := [
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Delta, .Iota, .Epsilon, .Beta, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Rho, .Upsilon, .Theta, .Rho, .Alpha, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Omega, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Xi, .Eta, .Rho, .Alpha, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Eta, .SigmaFinal],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Nu],
    [.Lambda, .Alpha, .Beta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Alpha, .Iota, .Gamma, .Upsilon, .Pi, .Tau, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Pi, .Omicron, .Theta, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_237_pair : verseCount .Greek v0_237 = 83 ∧ verseTotal .Greek v0_237 = 6815 := ⟨rfl, rfl⟩

/-- Hebrews 11:30 (Pym 48, 6165). -/
def v0_238 : VerseOf .Greek := [
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Iota, .Chi, .Eta],
    [.Iota, .Epsilon, .Rho, .Iota, .Chi, .Omega],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Alpha, .Nu],
    [.Kappa, .Upsilon, .Kappa, .Lambda, .Omega, .Theta, .Epsilon, .Nu, .Tau, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal]
  ]
theorem v0_238_pair : verseCount .Greek v0_238 = 48 ∧ verseTotal .Greek v0_238 = 6165 := ⟨rfl, rfl⟩

/-- Hebrews 11:31 (Pym 76, 7816). -/
def v0_239 : VerseOf .Greek := [
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Rho, .Alpha, .Alpha, .Beta],
    [.Eta],
    [.Pi, .Omicron, .Rho, .Nu, .Eta],
    [.Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Pi, .Omega, .Lambda, .Epsilon, .Tau, .Omicron],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Iota, .Theta, .Eta, .Sigma, .Alpha, .Sigma, .Iota, .Nu],
    [.Delta, .Epsilon, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Eta],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Kappa, .Omicron, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .SigmaFinal]
  ]
theorem v0_239_pair : verseCount .Greek v0_239 = 76 ∧ verseTotal .Greek v0_239 = 7816 := ⟨rfl, rfl⟩

/-- Hebrews 11:32 (Pym 102, 12468). -/
def v0_240 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota],
    [.Epsilon, .Tau, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Epsilon, .Pi, .Iota, .Lambda, .Epsilon, .Iota, .Psi, .Epsilon, .Iota],
    [.Mu, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Iota, .Eta, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Omicron],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Gamma, .Epsilon, .Delta, .Epsilon, .Omega, .Nu],
    [.Beta, .Alpha, .Rho, .Alpha, .Kappa],
    [.Sigma, .Alpha, .Mu, .Psi, .Omega, .Nu],
    [.Iota, .Epsilon, .Phi, .Theta, .Alpha, .Epsilon],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Alpha, .Mu, .Omicron, .Upsilon, .Eta, .Lambda],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu]
  ]
theorem v0_240_pair : verseCount .Greek v0_240 = 102 ∧ verseTotal .Greek v0_240 = 12468 := ⟨rfl, rfl⟩

/-- Hebrews 11:33 (Pym 94, 10956). -/
def v0_241 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Omega, .Nu, .Iota, .Sigma, .Alpha, .Nu, .Tau, .Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Rho, .Gamma, .Alpha, .Sigma, .Alpha, .Nu, .Tau, .Omicron],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Upsilon, .Chi, .Omicron, .Nu],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omega, .Nu],
    [.Epsilon, .Phi, .Rho, .Alpha, .Xi, .Alpha, .Nu],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Alpha],
    [.Lambda, .Epsilon, .Omicron, .Nu, .Tau, .Omega, .Nu]
  ]
theorem v0_241_pair : verseCount .Greek v0_241 = 94 ∧ verseTotal .Greek v0_241 = 10956 := ⟨rfl, rfl⟩

/-- Hebrews 11:34 (Pym 115, 11863). -/
def v0_242 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Beta, .Epsilon, .Sigma, .Alpha, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu],
    [.Pi, .Upsilon, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Phi, .Upsilon, .Gamma, .Omicron, .Nu],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Alpha],
    [.Mu, .Alpha, .Chi, .Alpha, .Iota, .Rho, .Eta, .SigmaFinal],
    [.Epsilon, .Delta, .Upsilon, .Nu, .Alpha, .Mu, .Omega, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Iota, .Sigma, .Chi, .Upsilon, .Rho, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Mu, .Omega],
    [.Pi, .Alpha, .Rho, .Epsilon, .Mu, .Beta, .Omicron, .Lambda, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Lambda, .Iota, .Nu, .Alpha, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Tau, .Rho, .Iota, .Omega, .Nu]
  ]
theorem v0_242_pair : verseCount .Greek v0_242 = 115 ∧ verseTotal .Greek v0_242 = 11863 := ⟨rfl, rfl⟩

/-- Hebrews 11:35 (Pym 122, 16408). -/
def v0_243 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Epsilon, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Tau, .Upsilon, .Mu, .Pi, .Alpha, .Nu, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Epsilon, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Tau, .Rho, .Omega, .Sigma, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Rho, .Epsilon, .Iota, .Tau, .Tau, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Upsilon, .Chi, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_243_pair : verseCount .Greek v0_243 = 122 ∧ verseTotal .Greek v0_243 = 16408 := ⟨rfl, rfl⟩

/-- Hebrews 11:36 (Pym 61, 5980). -/
def v0_244 : VerseOf .Greek := [
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Mu, .Pi, .Alpha, .Iota, .Gamma, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Sigma, .Tau, .Iota, .Gamma, .Omega, .Nu],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu],
    [.Epsilon, .Tau, .Iota],
    [.Delta, .Epsilon],
    [.Delta, .Epsilon, .Sigma, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta, .SigmaFinal]
  ]
theorem v0_244_pair : verseCount .Greek v0_244 = 61 ∧ verseTotal .Greek v0_244 = 5980 := ⟨rfl, rfl⟩

/-- Hebrews 11:37 (Pym 115, 10169). -/
def v0_245 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Iota, .Theta, .Alpha, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Pi, .Rho, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Phi, .Omicron, .Nu, .Omega],
    [.Mu, .Alpha, .Chi, .Alpha, .Iota, .Rho, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Omicron, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Mu, .Eta, .Lambda, .Omega, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Iota, .Gamma, .Epsilon, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon, .Rho, .Mu, .Alpha, .Sigma, .Iota, .Nu],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Theta, .Lambda, .Iota, .Beta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Upsilon, .Chi, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v0_245_pair : verseCount .Greek v0_245 = 115 ∧ verseTotal .Greek v0_245 = 10169 := ⟨rfl, rfl⟩

/-- Hebrews 11:38 (Pym 78, 6692). -/
def v0_246 : VerseOf .Greek := [
    [.Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Nu],
    [.Alpha, .Xi, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Epsilon, .Rho, .Eta, .Mu, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Lambda, .Alpha, .Nu, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Rho, .Epsilon, .Sigma, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Pi, .Eta, .Lambda, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Omicron, .Pi, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_246_pair : verseCount .Greek v0_246 = 78 ∧ verseTotal .Greek v0_246 = 6692 := ⟨rfl, rfl⟩

/-- Hebrews 11:39 (Pym 61, 6105). -/
def v0_247 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Kappa, .Omicron, .Mu, .Iota, .Sigma, .Alpha, .Nu, .Tau, .Omicron],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .Nu]
  ]
theorem v0_247_pair : verseCount .Greek v0_247 = 61 ∧ verseTotal .Greek v0_247 = 6105 := ⟨rfl, rfl⟩

/-- Hebrews 11:40 (Pym 63, 10001). -/
def v0_248 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Rho, .Epsilon, .Iota, .Tau, .Tau, .Omicron, .Nu],
    [.Tau, .Iota],
    [.Pi, .Rho, .Omicron, .Beta, .Lambda, .Epsilon, .Psi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omega, .Theta, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_248_pair : verseCount .Greek v0_248 = 63 ∧ verseTotal .Greek v0_248 = 10001 := ⟨rfl, rfl⟩

/-- Hebrews 12:1 (Pym 148, 15270). -/
def v0_249 : VerseOf .Greek := [
    [.Tau, .Omicron, .Iota, .Gamma, .Alpha, .Rho, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Sigma, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Nu, .Epsilon, .Phi, .Omicron, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omega, .Nu],
    [.Omicron, .Gamma, .Kappa, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Theta, .Epsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Upsilon, .Pi, .Epsilon, .Rho, .Iota, .Sigma, .Tau, .Alpha, .Tau, .Omicron, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Nu],
    [.Delta, .Iota],
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta, .SigmaFinal],
    [.Tau, .Rho, .Epsilon, .Chi, .Omega, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Alpha, .Gamma, .Omega, .Nu, .Alpha]
  ]
theorem v0_249_pair : verseCount .Greek v0_249 = 148 ∧ verseTotal .Greek v0_249 = 15270 := ⟨rfl, rfl⟩

/-- Hebrews 12:2 (Pym 149, 19992). -/
def v0_250 : VerseOf .Greek := [
    [.Alpha, .Phi, .Omicron, .Rho, .Omega, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Eta, .Gamma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omega, .Tau, .Eta, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Chi, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Mu, .Epsilon, .Iota, .Nu, .Epsilon, .Nu],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Phi, .Rho, .Omicron, .Nu, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Delta, .Epsilon, .Xi, .Iota, .Alpha],
    [.Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Epsilon, .Kappa, .Alpha, .Theta, .Iota, .Kappa, .Epsilon, .Nu]
  ]
theorem v0_250_pair : verseCount .Greek v0_250 = 149 ∧ verseTotal .Greek v0_250 = 19992 := ⟨rfl, rfl⟩

/-- Hebrews 12:3 (Pym 109, 14165). -/
def v0_251 : VerseOf .Greek := [
    [.Alpha, .Nu, .Alpha, .Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Iota, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Upsilon, .Pi, .Omicron, .Mu, .Epsilon, .Mu, .Epsilon, .Nu, .Eta, .Kappa, .Omicron, .Tau, .Alpha],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Iota, .Lambda, .Omicron, .Gamma, .Iota, .Alpha, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Mu, .Eta, .Tau, .Epsilon],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Psi, .Upsilon, .Chi, .Alpha, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Kappa, .Lambda, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v0_251_pair : verseCount .Greek v0_251 = 109 ∧ verseTotal .Greek v0_251 = 14165 := ⟨rfl, rfl⟩

/-- Hebrews 12:4 (Pym 60, 7205). -/
def v0_252 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Pi, .Omega],
    [.Mu, .Epsilon, .Chi, .Rho, .Iota, .SigmaFinal],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Iota, .Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Tau, .Eta, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Nu],
    [.Alpha, .Nu, .Tau, .Alpha, .Gamma, .Omega, .Nu, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v0_252_pair : verseCount .Greek v0_252 = 60 ∧ verseTotal .Greek v0_252 = 7205 := ⟨rfl, rfl⟩

/-- Hebrews 12:5 (Pym 109, 12396). -/
def v0_253 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Lambda, .Eta, .Sigma, .Theta, .Epsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omega, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Iota, .Epsilon],
    [.Mu, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omega, .Rho, .Epsilon, .Iota],
    [.Pi, .Alpha, .Iota, .Delta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Epsilon, .Kappa, .Lambda, .Upsilon, .Omicron, .Upsilon],
    [.Upsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_253_pair : verseCount .Greek v0_253 = 109 ∧ verseTotal .Greek v0_253 = 12396 := ⟨rfl, rfl⟩

/-- Hebrews 12:6 (Pym 56, 4457). -/
def v0_254 : VerseOf .Greek := [
    [.Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Iota, .Delta, .Epsilon, .Upsilon, .Epsilon, .Iota],
    [.Mu, .Alpha, .Sigma, .Tau, .Iota, .Gamma, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Epsilon, .Chi, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_254_pair : verseCount .Greek v0_254 = 56 ∧ verseTotal .Greek v0_254 = 4457 := ⟨rfl, rfl⟩

/-- Hebrews 12:7 (Pym 74, 8134). -/
def v0_255 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Iota, .Delta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Upsilon, .Pi, .Omicron, .Mu, .Epsilon, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Omega, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Phi, .Epsilon, .Rho, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Iota, .Delta, .Epsilon, .Upsilon, .Epsilon, .Iota],
    [.Pi, .Alpha, .Tau, .Eta, .Rho]
  ]
theorem v0_255_pair : verseCount .Greek v0_255 = 74 ∧ verseTotal .Greek v0_255 = 8134 := ⟨rfl, rfl⟩

/-- Hebrews 12:8 (Pym 66, 7248). -/
def v0_256 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Pi, .Alpha, .Iota, .Delta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Omicron, .Chi, .Omicron, .Iota],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Alpha, .Sigma, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Rho, .Alpha],
    [.Nu, .Omicron, .Theta, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Chi],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon]
  ]
theorem v0_256_pair : verseCount .Greek v0_256 = 66 ∧ verseTotal .Greek v0_256 = 7248 := ⟨rfl, rfl⟩

/-- Hebrews 12:9 (Pym 116, 13883). -/
def v0_257 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Pi, .Alpha, .Iota, .Delta, .Epsilon, .Upsilon, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Epsilon, .Tau, .Rho, .Epsilon, .Pi, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Omicron, .Upsilon],
    [.Pi, .Omicron, .Lambda, .Upsilon],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Gamma, .Eta, .Sigma, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Tau, .Rho, .Iota],
    [.Tau, .Omega, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Zeta, .Eta, .Sigma, .Omicron, .Mu, .Epsilon, .Nu]
  ]
theorem v0_257_pair : verseCount .Greek v0_257 = 116 ∧ verseTotal .Greek v0_257 = 13883 := ⟨rfl, rfl⟩

/-- Hebrews 12:10 (Pym 99, 9888). -/
def v0_258 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Lambda, .Iota, .Gamma, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Delta, .Omicron, .Kappa, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Iota, .Delta, .Epsilon, .Upsilon, .Omicron, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Sigma, .Upsilon, .Mu, .Phi, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Tau, .Alpha, .Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Tau, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_258_pair : verseCount .Greek v0_258 = 99 ∧ verseTotal .Greek v0_258 = 9888 := ⟨rfl, rfl⟩

/-- Hebrews 12:11 (Pym 123, 10515). -/
def v0_259 : VerseOf .Greek := [
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Iota, .Delta, .Epsilon, .Iota, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Rho, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota],
    [.Chi, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Lambda, .Upsilon, .Pi, .Eta, .SigmaFinal],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Iota, .Kappa, .Omicron, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Upsilon, .Mu, .Nu, .Alpha, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Delta, .Iota, .Delta, .Omega, .Sigma, .Iota, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal]
  ]
theorem v0_259_pair : verseCount .Greek v0_259 = 123 ∧ verseTotal .Greek v0_259 = 10515 := ⟨rfl, rfl⟩

/-- Hebrews 12:12 (Pym 55, 5029). -/
def v0_260 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Epsilon, .Lambda, .Upsilon, .Mu, .Epsilon, .Nu, .Alpha],
    [.Gamma, .Omicron, .Nu, .Alpha, .Tau, .Alpha],
    [.Alpha, .Nu, .Omicron, .Rho, .Theta, .Omega, .Sigma, .Alpha, .Tau, .Epsilon]
  ]
theorem v0_260_pair : verseCount .Greek v0_260 = 55 ∧ verseTotal .Greek v0_260 = 5029 := ⟨rfl, rfl⟩

/-- Hebrews 12:13 (Pym 66, 7253). -/
def v0_261 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Rho, .Omicron, .Chi, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Rho, .Theta, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Tau, .Omicron],
    [.Chi, .Omega, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Tau, .Rho, .Alpha, .Pi, .Eta],
    [.Iota, .Alpha, .Theta, .Eta],
    [.Delta, .Epsilon],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu]
  ]
theorem v0_261_pair : verseCount .Greek v0_261 = 66 ∧ verseTotal .Greek v0_261 = 7253 := ⟨rfl, rfl⟩

/-- Hebrews 12:14 (Pym 66, 8853). -/
def v0_262 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .Nu],
    [.Delta, .Iota, .Omega, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Iota, .Alpha, .Sigma, .Mu, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Psi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu]
  ]
theorem v0_262_pair : verseCount .Greek v0_262 = 66 ∧ verseTotal .Greek v0_262 = 8853 := ⟨rfl, rfl⟩

/-- Hebrews 12:15 (Pym 101, 13793). -/
def v0_263 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Iota, .Sigma, .Kappa, .Omicron, .Pi, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Rho, .Iota, .Zeta, .Alpha],
    [.Pi, .Iota, .Kappa, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Omega],
    [.Phi, .Upsilon, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Epsilon, .Nu, .Omicron, .Chi, .Lambda, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Mu, .Iota, .Alpha, .Nu, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota]
  ]
theorem v0_263_pair : verseCount .Greek v0_263 = 101 ∧ verseTotal .Greek v0_263 = 13793 := ⟨rfl, rfl⟩

/-- Hebrews 12:16 (Pym 67, 9744). -/
def v0_264 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Nu, .Omicron, .SigmaFinal],
    [.Eta],
    [.Beta, .Epsilon, .Beta, .Eta, .Lambda, .Omicron, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Eta, .Sigma, .Alpha, .Upsilon],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Iota],
    [.Beta, .Rho, .Omega, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Mu, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Delta, .Epsilon, .Tau, .Omicron],
    [.Tau, .Alpha],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Tau, .Omicron, .Kappa, .Iota, .Alpha],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_264_pair : verseCount .Greek v0_264 = 67 ∧ verseTotal .Greek v0_264 = 9744 := ⟨rfl, rfl⟩

/-- Hebrews 12:17 (Pym 118, 11078). -/
def v0_265 : VerseOf .Greek := [
    [.Iota, .Sigma, .Tau, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Pi, .Epsilon, .Iota, .Tau, .Alpha],
    [.Theta, .Epsilon, .Lambda, .Omega, .Nu],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Iota, .Alpha, .Nu],
    [.Alpha, .Pi, .Epsilon, .Delta, .Omicron, .Kappa, .Iota, .Mu, .Alpha, .Sigma, .Theta, .Eta],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Iota, .Alpha, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Chi],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota, .Pi, .Epsilon, .Rho],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Delta, .Alpha, .Kappa, .Rho, .Upsilon, .Omega, .Nu],
    [.Epsilon, .Kappa, .Zeta, .Eta, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v0_265_pair : verseCount .Greek v0_265 = 118 ∧ verseTotal .Greek v0_265 = 11078 := ⟨rfl, rfl⟩

/-- Hebrews 12:18 (Pym 68, 10083). -/
def v0_266 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Alpha, .Tau, .Epsilon],
    [.Psi, .Eta, .Lambda, .Alpha, .Phi, .Omega, .Mu, .Epsilon, .Nu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Epsilon, .Kappa, .Alpha, .Upsilon, .Mu, .Epsilon, .Nu, .Omega],
    [.Pi, .Upsilon, .Rho, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Nu, .Omicron, .Phi, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Zeta, .Omicron, .Phi, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Upsilon, .Epsilon, .Lambda, .Lambda, .Eta]
  ]
theorem v0_266_pair : verseCount .Greek v0_266 = 68 ∧ verseTotal .Greek v0_266 = 10083 := ⟨rfl, rfl⟩

/-- Hebrews 12:19 (Pym 78, 9462). -/
def v0_267 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Alpha, .Lambda, .Pi, .Iota, .Gamma, .Gamma, .Omicron, .SigmaFinal],
    [.Eta, .Chi, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omega, .Nu, .Eta],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Eta, .SigmaFinal],
    [.Omicron, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Eta, .Tau, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Omicron],
    [.Mu, .Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Tau, .Epsilon, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu]
  ]
theorem v0_267_pair : verseCount .Greek v0_267 = 78 ∧ verseTotal .Greek v0_267 = 9462 := ⟨rfl, rfl⟩

/-- Hebrews 12:20 (Pym 64, 5279). -/
def v0_268 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Phi, .Epsilon, .Rho, .Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron],
    [.Delta, .Iota, .Alpha, .Sigma, .Tau, .Epsilon, .Lambda, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Nu],
    [.Theta, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Theta, .Iota, .Gamma, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Iota, .Theta, .Omicron, .Beta, .Omicron, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_268_pair : verseCount .Greek v0_268 = 64 ∧ verseTotal .Greek v0_268 = 5279 := ⟨rfl, rfl⟩

/-- Hebrews 12:21 (Pym 63, 7566). -/
def v0_269 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega],
    [.Phi, .Omicron, .Beta, .Epsilon, .Rho, .Omicron, .Nu],
    [.Eta, .Nu],
    [.Tau, .Omicron],
    [.Phi, .Alpha, .Nu, .Tau, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Phi, .Omicron, .Beta, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Tau, .Rho, .Omicron, .Mu, .Omicron, .SigmaFinal]
  ]
theorem v0_269_pair : verseCount .Greek v0_269 = 63 ∧ verseTotal .Greek v0_269 = 7566 := ⟨rfl, rfl⟩

/-- Hebrews 12:22 (Pym 89, 9453). -/
def v0_270 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Alpha, .Tau, .Epsilon],
    [.Sigma, .Iota, .Omega, .Nu],
    [.Omicron, .Rho, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Zeta, .Omega, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Epsilon, .Pi, .Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Upsilon, .Rho, .Iota, .Alpha, .Sigma, .Iota, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega, .Nu],
    [.Pi, .Alpha, .Nu, .Eta, .Gamma, .Upsilon, .Rho, .Epsilon, .Iota]
  ]
theorem v0_270_pair : verseCount .Greek v0_270 = 89 ∧ verseTotal .Greek v0_270 = 9453 := ⟨rfl, rfl⟩

/-- Hebrews 12:23 (Pym 93, 11795). -/
def v0_271 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Tau, .Omicron, .Kappa, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Rho, .Iota, .Tau, .Eta],
    [.Theta, .Epsilon, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Sigma, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Nu],
    [.Tau, .Epsilon, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omega, .Mu, .Epsilon, .Nu, .Omega, .Nu]
  ]
theorem v0_271_pair : verseCount .Greek v0_271 = 93 ∧ verseTotal .Greek v0_271 = 11795 := ⟨rfl, rfl⟩

/-- Hebrews 12:24 (Pym 71, 5748). -/
def v0_272 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Eta, .SigmaFinal],
    [.Nu, .Epsilon, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Sigma, .Iota, .Tau, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Iota],
    [.Rho, .Alpha, .Nu, .Tau, .Iota, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Kappa, .Rho, .Epsilon, .Iota, .Tau, .Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Beta, .Epsilon, .Lambda]
  ]
theorem v0_272_pair : verseCount .Greek v0_272 = 71 ∧ verseTotal .Greek v0_272 = 5748 := ⟨rfl, rfl⟩

/-- Hebrews 12:25 (Pym 133, 12277). -/
def v0_273 : VerseOf .Greek := [
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Eta],
    [.Pi, .Alpha, .Rho, .Alpha, .Iota, .Tau, .Eta, .Sigma, .Eta, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Alpha],
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Xi, .Epsilon, .Phi, .Upsilon, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Gamma, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Iota, .Tau, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Rho, .Eta, .Mu, .Alpha, .Tau, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Alpha],
    [.Pi, .Omicron, .Lambda, .Upsilon],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Pi],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Rho, .Epsilon, .Phi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v0_273_pair : verseCount .Greek v0_273 = 133 ∧ verseTotal .Greek v0_273 = 12277 := ⟨rfl, rfl⟩

/-- Hebrews 12:26 (Pym 91, 10571). -/
def v0_274 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Eta],
    [.Phi, .Omega, .Nu, .Eta],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Epsilon, .Sigma, .Alpha, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Nu, .Upsilon, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Lambda, .Tau, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Tau, .Iota],
    [.Alpha, .Pi, .Alpha, .Xi],
    [.Epsilon, .Gamma, .Omega],
    [.Sigma, .Epsilon, .Iota, .Sigma, .Omega],
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu]
  ]
theorem v0_274_pair : verseCount .Greek v0_274 = 91 ∧ verseTotal .Greek v0_274 = 10571 := ⟨rfl, rfl⟩

/-- Hebrews 12:27 (Pym 74, 7902). -/
def v0_275 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Tau, .Iota],
    [.Alpha, .Pi, .Alpha, .Xi],
    [.Delta, .Eta, .Lambda, .Omicron, .Iota],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Alpha, .Lambda, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha, .Theta, .Epsilon, .Sigma, .Iota, .Nu],
    [.Omega, .SigmaFinal],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Eta, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Epsilon, .Iota, .Nu, .Eta],
    [.Tau, .Alpha],
    [.Mu, .Eta],
    [.Sigma, .Alpha, .Lambda, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Alpha]
  ]
theorem v0_275_pair : verseCount .Greek v0_275 = 74 ∧ verseTotal .Greek v0_275 = 7902 := ⟨rfl, rfl⟩

/-- Hebrews 12:28 (Pym 96, 12230). -/
def v0_276 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Alpha, .Sigma, .Alpha, .Lambda, .Epsilon, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Omega, .Mu, .Epsilon, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Delta, .Iota],
    [.Eta, .SigmaFinal],
    [.Lambda, .Alpha, .Tau, .Rho, .Epsilon, .Upsilon, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Upsilon, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Omega, .SigmaFinal],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Epsilon, .Upsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_276_pair : verseCount .Greek v0_276 = 96 ∧ verseTotal .Greek v0_276 = 12230 := ⟨rfl, rfl⟩

/-- Hebrews 12:29 (Pym 30, 2720). -/
def v0_277 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Pi, .Upsilon, .Rho],
    [.Kappa, .Alpha, .Tau, .Alpha, .Nu, .Alpha, .Lambda, .Iota, .Sigma, .Kappa, .Omicron, .Nu]
  ]
theorem v0_277_pair : verseCount .Greek v0_277 = 30 ∧ verseTotal .Greek v0_277 = 2720 := ⟨rfl, rfl⟩

/-- Hebrews 13:1 (Pym 17, 2299). -/
def v0_278 : VerseOf .Greek := [
    [.Eta],
    [.Phi, .Iota, .Lambda, .Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Iota, .Alpha],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Tau, .Omega]
  ]
theorem v0_278_pair : verseCount .Greek v0_278 = 17 ∧ verseTotal .Greek v0_278 = 2299 := ⟨rfl, rfl⟩

/-- Hebrews 13:2 (Pym 69, 5598). -/
def v0_279 : VerseOf .Greek := [
    [.Tau, .Eta, .SigmaFinal],
    [.Phi, .Iota, .Lambda, .Omicron, .Xi, .Epsilon, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Mu, .Eta],
    [.Epsilon, .Pi, .Iota, .Lambda, .Alpha, .Nu, .Theta, .Alpha, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Lambda, .Alpha, .Theta, .Omicron, .Nu],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Xi, .Epsilon, .Nu, .Iota, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_279_pair : verseCount .Greek v0_279 = 69 ∧ verseTotal .Greek v0_279 = 5598 := ⟨rfl, rfl⟩

/-- Hebrews 13:3 (Pym 74, 12208). -/
def v0_280 : VerseOf .Greek := [
    [.Mu, .Iota, .Mu, .Nu, .Eta, .Sigma, .Kappa, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Delta, .Epsilon, .Sigma, .Mu, .Iota, .Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Delta, .Epsilon, .Delta, .Epsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Upsilon, .Chi, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Iota]
  ]
theorem v0_280_pair : verseCount .Greek v0_280 = 74 ∧ verseTotal .Greek v0_280 = 12208 := ⟨rfl, rfl⟩

/-- Hebrews 13:4 (Pym 67, 5573). -/
def v0_281 : VerseOf .Greek := [
    [.Tau, .Iota, .Mu, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Gamma, .Alpha, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Kappa, .Omicron, .Iota, .Tau, .Eta],
    [.Alpha, .Mu, .Iota, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Omicron, .Iota, .Chi, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal]
  ]
theorem v0_281_pair : verseCount .Greek v0_281 = 67 ∧ verseTotal .Greek v0_281 = 5573 := ⟨rfl, rfl⟩

/-- Hebrews 13:5 (Pym 83, 9856). -/
def v0_282 : VerseOf .Greek := [
    [.Alpha, .Phi, .Iota, .Lambda, .Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Tau, .Rho, .Omicron, .Pi, .Omicron, .SigmaFinal],
    [.Alpha, .Rho, .Kappa, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Iota, .Rho, .Eta, .Kappa, .Epsilon, .Nu],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Sigma, .Epsilon],
    [.Alpha, .Nu, .Omega],
    [.Omicron, .Upsilon, .Delta],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Sigma, .Epsilon],
    [.Epsilon, .Gamma, .Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Iota, .Pi, .Omega]
  ]
theorem v0_282_pair : verseCount .Greek v0_282 = 83 ∧ verseTotal .Greek v0_282 = 9856 := ⟨rfl, rfl⟩

/-- Hebrews 13:6 (Pym 73, 7683). -/
def v0_283 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Theta, .Alpha, .Rho, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Beta, .Omicron, .Eta, .Theta, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Phi, .Omicron, .Beta, .Eta, .Theta, .Eta, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Iota],
    [.Mu, .Omicron, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal]
  ]
theorem v0_283_pair : verseCount .Greek v0_283 = 73 ∧ verseTotal .Greek v0_283 = 7683 := ⟨rfl, rfl⟩

/-- Hebrews 13:7 (Pym 116, 14958). -/
def v0_284 : VerseOf .Greek := [
    [.Mu, .Nu, .Eta, .Mu, .Omicron, .Nu, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Eta, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Theta, .Epsilon, .Omega, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Rho, .Omicron, .Phi, .Eta, .SigmaFinal],
    [.Mu, .Iota, .Mu, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_284_pair : verseCount .Greek v0_284 = 116 ∧ verseTotal .Greek v0_284 = 14958 := ⟨rfl, rfl⟩

/-- Hebrews 13:8 (Pym 50, 7010). -/
def v0_285 : VerseOf .Greek := [
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Chi, .Theta, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha, .SigmaFinal]
  ]
theorem v0_285_pair : verseCount .Greek v0_285 = 50 ∧ verseTotal .Greek v0_285 = 7010 := ⟨rfl, rfl⟩

/-- Hebrews 13:9 (Pym 117, 11012). -/
def v0_286 : VerseOf .Greek := [
    [.Delta, .Iota, .Delta, .Alpha, .Chi, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Kappa, .Iota, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Xi, .Epsilon, .Nu, .Alpha, .Iota, .SigmaFinal],
    [.Mu, .Eta],
    [.Pi, .Alpha, .Rho, .Alpha, .Phi, .Epsilon, .Rho, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Iota],
    [.Beta, .Epsilon, .Beta, .Alpha, .Iota, .Omicron, .Upsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Nu],
    [.Omicron, .Upsilon],
    [.Beta, .Rho, .Omega, .Mu, .Alpha, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Omega, .Phi, .Epsilon, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_286_pair : verseCount .Greek v0_286 = 117 ∧ verseTotal .Greek v0_286 = 11012 := ⟨rfl, rfl⟩

/-- Hebrews 13:10 (Pym 66, 7988). -/
def v0_287 : VerseOf .Greek := [
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Xi],
    [.Omicron, .Upsilon],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Tau, .Eta],
    [.Sigma, .Kappa, .Eta, .Nu, .Eta],
    [.Lambda, .Alpha, .Tau, .Rho, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_287_pair : verseCount .Greek v0_287 = 66 ∧ verseTotal .Greek v0_287 = 7988 := ⟨rfl, rfl⟩

/-- Hebrews 13:11 (Pym 102, 14295). -/
def v0_288 : VerseOf .Greek := [
    [.Omega, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Iota, .Sigma, .Phi, .Epsilon, .Rho, .Epsilon, .Tau, .Alpha, .Iota],
    [.Zeta, .Omega, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Alpha, .Gamma, .Iota, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Alpha, .Iota, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Xi, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Mu, .Beta, .Omicron, .Lambda, .Eta, .SigmaFinal]
  ]
theorem v0_288_pair : verseCount .Greek v0_288 = 102 ∧ verseTotal .Greek v0_288 = 14295 := ⟨rfl, rfl⟩

/-- Hebrews 13:12 (Pym 63, 6000). -/
def v0_289 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Gamma, .Iota, .Alpha, .Sigma, .Eta],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Delta, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Epsilon, .Xi, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Upsilon, .Lambda, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Theta, .Epsilon, .Nu]
  ]
theorem v0_289_pair : verseCount .Greek v0_289 = 63 ∧ verseTotal .Greek v0_289 = 6000 := ⟨rfl, rfl⟩

/-- Hebrews 13:13 (Pym 67, 9015). -/
def v0_290 : VerseOf .Greek := [
    [.Tau, .Omicron, .Iota, .Nu, .Upsilon, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Rho, .Chi, .Omega, .Mu, .Epsilon, .Theta, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Xi, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Mu, .Beta, .Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Nu, .Epsilon, .Iota, .Delta, .Iota, .Sigma, .Mu, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Phi, .Epsilon, .Rho, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_290_pair : verseCount .Greek v0_290 = 67 ∧ verseTotal .Greek v0_290 = 9015 := ⟨rfl, rfl⟩

/-- Hebrews 13:14 (Pym 54, 5430). -/
def v0_291 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Omega, .Delta, .Epsilon],
    [.Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota, .Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu]
  ]
theorem v0_291_pair : verseCount .Greek v0_291 = 54 ∧ verseTotal .Greek v0_291 = 5430 := ⟨rfl, rfl⟩

/-- Hebrews 13:15 (Pym 96, 16049). -/
def v0_292 : VerseOf .Greek := [
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Nu, .Alpha, .Phi, .Epsilon, .Rho, .Omega, .Mu, .Epsilon, .Nu],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Alpha, .Iota, .Nu, .Epsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Chi, .Epsilon, .Iota, .Lambda, .Epsilon, .Omega, .Nu],
    [.Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_292_pair : verseCount .Greek v0_292 = 96 ∧ verseTotal .Greek v0_292 = 16049 := ⟨rfl, rfl⟩

/-- Hebrews 13:16 (Pym 76, 6955). -/
def v0_293 : VerseOf .Greek := [
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Upsilon, .Pi, .Omicron, .Iota, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Mu, .Eta],
    [.Epsilon, .Pi, .Iota, .Lambda, .Alpha, .Nu, .Theta, .Alpha, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omicron, .Iota, .Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Upsilon, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal]
  ]
theorem v0_293_pair : verseCount .Greek v0_293 = 76 ∧ verseTotal .Greek v0_293 = 6955 := ⟨rfl, rfl⟩

/-- Hebrews 13:17 (Pym 152, 22593). -/
def v0_294 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Iota, .Theta, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Eta, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Iota, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Gamma, .Rho, .Upsilon, .Pi, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Omega, .Nu],
    [.Psi, .Upsilon, .Chi, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Delta, .Omega, .Sigma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Chi, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Omicron, .Iota, .Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Sigma, .Tau, .Epsilon, .Nu, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Lambda, .Upsilon, .Sigma, .Iota, .Tau, .Epsilon, .Lambda, .Epsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron]
  ]
theorem v0_294_pair : verseCount .Greek v0_294 = 152 ∧ verseTotal .Greek v0_294 = 22593 := ⟨rfl, rfl⟩

/-- Hebrews 13:18 (Pym 88, 8794). -/
def v0_295 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Pi, .Epsilon, .Iota, .Theta, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Lambda, .Eta, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Delta, .Eta, .Sigma, .Iota, .Nu],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Theta, .Epsilon, .Lambda, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Rho, .Epsilon, .Phi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v0_295_pair : verseCount .Greek v0_295 = 88 ∧ verseTotal .Greek v0_295 = 8794 := ⟨rfl, rfl⟩

/-- Hebrews 13:19 (Pym 59, 8006). -/
def v0_296 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Tau, .Epsilon, .Rho, .Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Alpha, .Chi, .Iota, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Tau, .Alpha, .Theta, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_296_pair : verseCount .Greek v0_296 = 59 ∧ verseTotal .Greek v0_296 = 8006 := ⟨rfl, rfl⟩

/-- Hebrews 13:20 (Pym 105, 11753). -/
def v0_297 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Nu, .Alpha, .Gamma, .Alpha, .Gamma, .Omega, .Nu],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Mu, .Epsilon, .Nu, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Iota],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Eta, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu]
  ]
theorem v0_297_pair : verseCount .Greek v0_297 = 105 ∧ verseTotal .Greek v0_297 = 11753 := ⟨rfl, rfl⟩

/-- Hebrews 13:21 (Pym 123, 16074). -/
def v0_298 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Tau, .Iota, .Sigma, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Omega],
    [.Eta],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Alpha, .Mu, .Eta, .Nu]
  ]
theorem v0_298_pair : verseCount .Greek v0_298 = 123 ∧ verseTotal .Greek v0_298 = 16074 := ⟨rfl, rfl⟩

/-- Hebrews 13:22 (Pym 80, 9318). -/
def v0_299 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omega],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Alpha, .Nu, .Epsilon, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Iota, .Alpha],
    [.Beta, .Rho, .Alpha, .Chi, .Epsilon, .Omega, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_299_pair : verseCount .Greek v0_299 = 80 ∧ verseTotal .Greek v0_299 = 9318 := ⟨rfl, rfl⟩

/-- Hebrews 13:23 (Pym 74, 8923). -/
def v0_300 : VerseOf .Greek := [
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Tau, .Iota, .Mu, .Omicron, .Theta, .Epsilon, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Lambda, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Mu, .Epsilon, .Theta],
    [.Omicron, .Upsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Alpha, .Chi, .Iota, .Omicron, .Nu],
    [.Epsilon, .Rho, .Chi, .Eta, .Tau, .Alpha, .Iota],
    [.Omicron, .Psi, .Omicron, .Mu, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_300_pair : verseCount .Greek v0_300 = 74 ∧ verseTotal .Greek v0_300 = 8923 := ⟨rfl, rfl⟩

/-- Hebrews 13:24 (Pym 81, 9804). -/
def v0_301 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Sigma, .Pi, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Tau, .Alpha, .Lambda, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_301_pair : verseCount .Greek v0_301 = 81 ∧ verseTotal .Greek v0_301 = 9804 := ⟨rfl, rfl⟩

/-- Hebrews 13:25 (Pym 20, 3836). -/
def v0_302 : VerseOf .Greek := [
    [.Eta],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_302_pair : verseCount .Greek v0_302 = 20 ∧ verseTotal .Greek v0_302 = 3836 := ⟨rfl, rfl⟩
