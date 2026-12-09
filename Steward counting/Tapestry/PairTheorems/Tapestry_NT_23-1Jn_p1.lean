/-!
# The Tapestry — NT 23-1Jn, part 1 of 1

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


/-- 1 John 1:1 (Pym 102, 11673). -/
def v0_0 : VerseOf .Greek := [
    [.Omicron],
    [.Eta, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Kappa, .Eta, .Kappa, .Omicron, .Alpha, .Mu, .Epsilon, .Nu],
    [.Omicron],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Omicron],
    [.Epsilon, .Theta, .Epsilon, .Alpha, .Sigma, .Alpha, .Mu, .Epsilon, .Theta, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Chi, .Epsilon, .Iota, .Rho, .Epsilon, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Psi, .Eta, .Lambda, .Alpha, .Phi, .Eta, .Sigma, .Alpha, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .SigmaFinal]
  ]
theorem v0_0_pair : verseCount .Greek v0_0 = 102 ∧ verseTotal .Greek v0_0 = 11673 := ⟨rfl, rfl⟩

/-- 1 John 1:2 (Pym 113, 11893). -/
def v0_1 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Zeta, .Omega, .Eta],
    [.Epsilon, .Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omicron, .Mu, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Theta, .Eta],
    [.Eta, .Mu, .Iota, .Nu]
  ]
theorem v0_1_pair : verseCount .Greek v0_1 = 113 ∧ verseTotal .Greek v0_1 = 11893 := ⟨rfl, rfl⟩

/-- 1 John 1:3 (Pym 139, 14824). -/
def v0_2 : VerseOf .Greek := [
    [.Omicron],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Eta, .Kappa, .Omicron, .Alpha, .Mu, .Epsilon, .Nu],
    [.Alpha, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omicron, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Eta, .Tau, .Epsilon],
    [.Mu, .Epsilon, .Theta],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Iota, .Alpha],
    [.Delta, .Epsilon],
    [.Eta],
    [.Eta, .Mu, .Epsilon, .Tau, .Epsilon, .Rho, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_2_pair : verseCount .Greek v0_2 = 139 ∧ verseTotal .Greek v0_2 = 14824 := ⟨rfl, rfl⟩

/-- 1 John 1:4 (Pym 45, 4948). -/
def v0_3 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Gamma, .Rho, .Alpha, .Phi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Eta],
    [.Chi, .Alpha, .Rho, .Alpha],
    [.Eta, .Mu, .Omega, .Nu],
    [.Eta],
    [.Pi, .Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Mu, .Epsilon, .Nu, .Eta]
  ]
theorem v0_3_pair : verseCount .Greek v0_3 = 45 ∧ verseTotal .Greek v0_3 = 4948 := ⟨rfl, rfl⟩

/-- 1 John 1:5 (Pym 103, 10282). -/
def v0_4 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Eta],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha],
    [.Eta, .Nu],
    [.Alpha, .Kappa, .Eta, .Kappa, .Omicron, .Alpha, .Mu, .Epsilon, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omicron, .Mu, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Phi, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Kappa, .Omicron, .Tau, .Iota, .Alpha],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Mu, .Iota, .Alpha]
  ]
theorem v0_4_pair : verseCount .Greek v0_4 = 103 ∧ verseTotal .Greek v0_4 = 10282 := ⟨rfl, rfl⟩

/-- 1 John 1:6 (Pym 93, 10967). -/
def v0_5 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Iota, .Pi, .Omega, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Kappa, .Omicron, .Tau, .Epsilon, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omega, .Mu, .Epsilon, .Nu],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v0_5_pair : verseCount .Greek v0_5 = 93 ∧ verseTotal .Greek v0_5 = 10967 := ⟨rfl, rfl⟩

/-- 1 John 1:7 (Pym 124, 18394). -/
def v0_6 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Phi, .Omega, .Tau, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omega, .Mu, .Epsilon, .Nu],
    [.Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Phi, .Omega, .Tau, .Iota],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Zeta, .Epsilon, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_6_pair : verseCount .Greek v0_6 = 124 ∧ verseTotal .Greek v0_6 = 18394 := ⟨rfl, rfl⟩

/-- 1 John 1:8 (Pym 70, 6942). -/
def v0_7 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Iota, .Pi, .Omega, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Lambda, .Alpha, .Nu, .Omega, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu]
  ]
theorem v0_7_pair : verseCount .Greek v0_7 = 70 ∧ verseTotal .Greek v0_7 = 6942 := ⟨rfl, rfl⟩

/-- 1 John 1:9 (Pym 100, 8404). -/
def v0_8 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Omega, .Mu, .Epsilon, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Phi, .Eta],
    [.Eta, .Mu, .Iota, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Sigma, .Eta],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Alpha, .Delta, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_8_pair : verseCount .Greek v0_8 = 100 ∧ verseTotal .Greek v0_8 = 8404 := ⟨rfl, rfl⟩

/-- 1 John 1:10 (Pym 75, 9141). -/
def v0_9 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Iota, .Pi, .Omega, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Chi],
    [.Eta, .Mu, .Alpha, .Rho, .Tau, .Eta, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Psi, .Epsilon, .Upsilon, .Sigma, .Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu]
  ]
theorem v0_9_pair : verseCount .Greek v0_9 = 75 ∧ verseTotal .Greek v0_9 = 9141 := ⟨rfl, rfl⟩

/-- 1 John 2:1 (Pym 100, 10733). -/
def v0_10 : VerseOf .Greek := [
    [.Tau, .Epsilon, .Kappa, .Nu, .Iota, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Gamma, .Rho, .Alpha, .Phi, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Eta, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Eta],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Tau, .Omicron, .Nu],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Nu]
  ]
theorem v0_10_pair : verseCount .Greek v0_10 = 100 ∧ verseTotal .Greek v0_10 = 10733 := ⟨rfl, rfl⟩

/-- 1 John 2:2 (Pym 87, 11503). -/
def v0_11 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Iota, .Lambda, .Alpha, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Omega, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omega, .Nu],
    [.Eta, .Mu, .Epsilon, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Omicron, .Lambda, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_11_pair : verseCount .Greek v0_11 = 87 ∧ verseTotal .Greek v0_11 = 11503 := ⟨rfl, rfl⟩

/-- 1 John 2:3 (Pym 62, 9066). -/
def v0_12 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omicron, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Nu, .Omega, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .Rho, .Omega, .Mu, .Epsilon, .Nu]
  ]
theorem v0_12_pair : verseCount .Greek v0_12 = 62 ∧ verseTotal .Greek v0_12 = 9066 := ⟨rfl, rfl⟩

/-- 1 John 2:4 (Pym 83, 12164). -/
def v0_13 : VerseOf .Greek := [
    [.Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Nu, .Omega, .Kappa, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Tau, .Eta, .Rho, .Omega, .Nu],
    [.Psi, .Epsilon, .Upsilon, .Sigma, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Eta],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_13_pair : verseCount .Greek v0_13 = 83 ∧ verseTotal .Greek v0_13 = 12164 := ⟨rfl, rfl⟩

/-- 1 John 2:5 (Pym 90, 14058). -/
def v0_14 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Delta],
    [.Alpha, .Nu],
    [.Tau, .Eta, .Rho, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Epsilon, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omega, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omicron, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu]
  ]
theorem v0_14_pair : verseCount .Greek v0_14 = 90 ∧ verseTotal .Greek v0_14 = 14058 := ⟨rfl, rfl⟩

/-- 1 John 2:6 (Pym 67, 7181). -/
def v0_15 : VerseOf .Greek := [
    [.Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota, .Nu],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Pi, .Alpha, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota, .Nu]
  ]
theorem v0_15_pair : verseCount .Greek v0_15 = 67 ∧ verseTotal .Greek v0_15 = 7181 := ⟨rfl, rfl⟩

/-- 1 John 2:7 (Pym 100, 8973). -/
def v0_16 : VerseOf .Greek := [
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota, .Nu, .Eta, .Nu],
    [.Gamma, .Rho, .Alpha, .Phi, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta, .Nu],
    [.Pi, .Alpha, .Lambda, .Alpha, .Iota, .Alpha, .Nu],
    [.Eta, .Nu],
    [.Epsilon, .Iota, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Pi],
    [.Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Eta],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta],
    [.Eta],
    [.Pi, .Alpha, .Lambda, .Alpha, .Iota, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Omicron, .Nu],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon]
  ]
theorem v0_16_pair : verseCount .Greek v0_16 = 100 ∧ verseTotal .Greek v0_16 = 8973 := ⟨rfl, rfl⟩

/-- 1 John 2:8 (Pym 100, 10342). -/
def v0_17 : VerseOf .Greek := [
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota, .Nu, .Eta, .Nu],
    [.Gamma, .Rho, .Alpha, .Phi, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Eta],
    [.Sigma, .Kappa, .Omicron, .Tau, .Iota, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Phi, .Omega, .SigmaFinal],
    [.Tau, .Omicron],
    [.Alpha, .Lambda, .Eta, .Theta, .Iota, .Nu, .Omicron, .Nu],
    [.Eta, .Delta, .Eta],
    [.Phi, .Alpha, .Iota, .Nu, .Epsilon, .Iota]
  ]
theorem v0_17_pair : verseCount .Greek v0_17 = 100 ∧ verseTotal .Greek v0_17 = 10342 := ⟨rfl, rfl⟩

/-- 1 John 2:9 (Pym 64, 10126). -/
def v0_18 : VerseOf .Greek := [
    [.Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Phi, .Omega, .Tau, .Iota],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Iota, .Sigma, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Kappa, .Omicron, .Tau, .Iota, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Iota]
  ]
theorem v0_18_pair : verseCount .Greek v0_18 = 64 ∧ verseTotal .Greek v0_18 = 10126 := ⟨rfl, rfl⟩

/-- 1 John 2:10 (Pym 61, 9199). -/
def v0_19 : VerseOf .Greek := [
    [.Omicron],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Phi, .Omega, .Tau, .Iota],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_19_pair : verseCount .Greek v0_19 = 61 ∧ verseTotal .Greek v0_19 = 9199 := ⟨rfl, rfl⟩

/-- 1 John 2:11 (Pym 117, 14994). -/
def v0_20 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Mu, .Iota, .Sigma, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Kappa, .Omicron, .Tau, .Iota, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Kappa, .Omicron, .Tau, .Iota, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Epsilon, .Nu],
    [.Pi, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Eta],
    [.Sigma, .Kappa, .Omicron, .Tau, .Iota, .Alpha],
    [.Epsilon, .Tau, .Upsilon, .Phi, .Lambda, .Omega, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_20_pair : verseCount .Greek v0_20 = 117 ∧ verseTotal .Greek v0_20 = 14994 := ⟨rfl, rfl⟩

/-- 1 John 2:12 (Pym 55, 7098). -/
def v0_21 : VerseOf .Greek := [
    [.Gamma, .Rho, .Alpha, .Phi, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Epsilon, .Kappa, .Nu, .Iota, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Phi, .Epsilon, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_21_pair : verseCount .Greek v0_21 = 55 ∧ verseTotal .Greek v0_21 = 7098 := ⟨rfl, rfl⟩

/-- 1 John 2:13 (Pym 78, 9586). -/
def v0_22 : VerseOf .Greek := [
    [.Gamma, .Rho, .Alpha, .Phi, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Nu, .Omega, .Kappa, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Phi, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Nu, .Epsilon, .Alpha, .Nu, .Iota, .Sigma, .Kappa, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Nu, .Epsilon, .Nu, .Iota, .Kappa, .Eta, .Kappa, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Nu]
  ]
theorem v0_22_pair : verseCount .Greek v0_22 = 78 ∧ verseTotal .Greek v0_22 = 9586 := ⟨rfl, rfl⟩

/-- 1 John 2:14 (Pym 157, 16609). -/
def v0_23 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Rho, .Alpha, .Psi, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Nu, .Omega, .Kappa, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Gamma, .Rho, .Alpha, .Psi, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Nu, .Omega, .Kappa, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Epsilon, .Gamma, .Rho, .Alpha, .Psi, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Nu, .Epsilon, .Alpha, .Nu, .Iota, .Sigma, .Kappa, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Sigma, .Chi, .Upsilon, .Rho, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Epsilon, .Nu, .Iota, .Kappa, .Eta, .Kappa, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Nu]
  ]
theorem v0_23_pair : verseCount .Greek v0_23 = 157 ∧ verseTotal .Greek v0_23 = 16609 := ⟨rfl, rfl⟩

/-- 1 John 2:15 (Pym 82, 9707). -/
def v0_24 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_24_pair : verseCount .Greek v0_24 = 82 ∧ verseTotal .Greek v0_24 = 9707 := ⟨rfl, rfl⟩

/-- 1 John 2:16 (Pym 117, 14361). -/
def v0_25 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega],
    [.Eta],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Alpha, .Lambda, .Alpha, .Zeta, .Omicron, .Nu, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Iota, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_25_pair : verseCount .Greek v0_25 = 117 ∧ verseTotal .Greek v0_25 = 14361 := ⟨rfl, rfl⟩

/-- 1 John 2:17 (Pym 75, 7380). -/
def v0_26 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Omicron, .Iota, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha]
  ]
theorem v0_26_pair : verseCount .Greek v0_26 = 75 ∧ verseTotal .Greek v0_26 = 7380 := ⟨rfl, rfl⟩

/-- 1 John 2:18 (Pym 120, 15199). -/
def v0_27 : VerseOf .Greek := [
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Alpha],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Eta],
    [.Omega, .Rho, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Nu, .Tau, .Iota, .Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Alpha, .Nu, .Tau, .Iota, .Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Alpha, .Sigma, .Iota, .Nu],
    [.Omicron, .Theta, .Epsilon, .Nu],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omicron, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Eta],
    [.Omega, .Rho, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_27_pair : verseCount .Greek v0_27 = 120 ∧ verseTotal .Greek v0_27 = 15199 := ⟨rfl, rfl⟩

/-- 1 John 2:19 (Pym 105, 11068). -/
def v0_28 : VerseOf .Greek := [
    [.Epsilon, .Xi],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Alpha, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Xi],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Xi],
    [.Eta, .Mu, .Omega, .Nu],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Mu, .Epsilon, .Mu, .Epsilon, .Nu, .Eta, .Kappa, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Alpha, .Nu],
    [.Mu, .Epsilon, .Theta],
    [.Eta, .Mu, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Iota, .Nu, .Alpha],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_28_pair : verseCount .Greek v0_28 = 105 ∧ verseTotal .Greek v0_28 = 11068 := ⟨rfl, rfl⟩

/-- 1 John 2:20 (Pym 45, 5014). -/
def v0_29 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Mu, .Alpha],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_29_pair : verseCount .Greek v0_29 = 45 ∧ verseTotal .Greek v0_29 = 5014 := ⟨rfl, rfl⟩

/-- 1 John 2:21 (Pym 89, 8895). -/
def v0_30 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Rho, .Alpha, .Psi, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_30_pair : verseCount .Greek v0_30 = 89 ∧ verseTotal .Greek v0_30 = 8895 := ⟨rfl, rfl⟩

/-- 1 John 2:22 (Pym 108, 14410). -/
def v0_31 : VerseOf .Greek := [
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Psi, .Epsilon, .Upsilon, .Sigma, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Omicron],
    [.Alpha, .Rho, .Nu, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Alpha, .Nu, .Tau, .Iota, .Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Rho, .Nu, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu]
  ]
theorem v0_31_pair : verseCount .Greek v0_31 = 108 ∧ verseTotal .Greek v0_31 = 14410 := ⟨rfl, rfl⟩

/-- 1 John 2:23 (Pym 70, 8004). -/
def v0_32 : VerseOf .Greek := [
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Rho, .Nu, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Omicron],
    [.Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Chi, .Epsilon, .Iota]
  ]
theorem v0_32_pair : verseCount .Greek v0_32 = 70 ∧ verseTotal .Greek v0_32 = 8004 := ⟨rfl, rfl⟩

/-- 1 John 2:24 (Pym 97, 12405). -/
def v0_33 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Pi],
    [.Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Tau, .Omega],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Mu, .Epsilon, .Iota, .Nu, .Eta],
    [.Omicron],
    [.Alpha, .Pi],
    [.Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Upsilon, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Tau, .Rho, .Iota],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota, .Tau, .Epsilon]
  ]
theorem v0_33_pair : verseCount .Greek v0_33 = 97 ∧ verseTotal .Greek v0_33 = 12405 := ⟨rfl, rfl⟩

/-- 1 John 2:25 (Pym 61, 5675). -/
def v0_34 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha],
    [.Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Tau, .Omicron],
    [.Eta, .Mu, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu]
  ]
theorem v0_34_pair : verseCount .Greek v0_34 = 61 ∧ verseTotal .Greek v0_34 = 5675 := ⟨rfl, rfl⟩

/-- 1 John 2:26 (Pym 35, 6459). -/
def v0_35 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Gamma, .Rho, .Alpha, .Psi, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omega, .Nu],
    [.Pi, .Lambda, .Alpha, .Nu, .Omega, .Nu, .Tau, .Omega, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_35_pair : verseCount .Greek v0_35 = 35 ∧ verseTotal .Greek v0_35 = 6459 := ⟨rfl, rfl⟩

/-- 1 John 2:27 (Pym 178, 21023). -/
def v0_36 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Mu, .Alpha],
    [.Omicron],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Eta],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda],
    [.Omega, .SigmaFinal],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Mu, .Alpha],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Delta, .Iota, .Delta, .Alpha, .Xi, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_36_pair : verseCount .Greek v0_36 = 178 ∧ verseTotal .Greek v0_36 = 21023 := ⟨rfl, rfl⟩

/-- 1 John 2:28 (Pym 93, 12605). -/
def v0_37 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Tau, .Epsilon, .Kappa, .Nu, .Iota, .Alpha],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Alpha, .Nu],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Theta, .Eta],
    [.Sigma, .Chi, .Omega, .Mu, .Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Theta, .Omega, .Mu, .Epsilon, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Alpha, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_37_pair : verseCount .Greek v0_37 = 93 ∧ verseTotal .Greek v0_37 = 12605 := ⟨rfl, rfl⟩

/-- 1 John 2:29 (Pym 76, 7634). -/
def v0_38 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Iota, .Delta, .Eta, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Pi, .Omicron, .Iota, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v0_38_pair : verseCount .Greek v0_38 = 76 ∧ verseTotal .Greek v0_38 = 7634 := ⟨rfl, rfl⟩

/-- 1 John 3:1 (Pym 107, 11016). -/
def v0_39 : VerseOf .Greek := [
    [.Iota, .Delta, .Epsilon, .Tau, .Epsilon],
    [.Pi, .Omicron, .Tau, .Alpha, .Pi, .Eta, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu],
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Lambda, .Eta, .Theta, .Omega, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Omicron],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Nu, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_39_pair : verseCount .Greek v0_39 = 107 ∧ verseTotal .Greek v0_39 = 11016 := ⟨rfl, rfl⟩

/-- 1 John 3:2 (Pym 113, 13513). -/
def v0_40 : VerseOf .Greek := [
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Pi, .Omega],
    [.Epsilon, .Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Theta, .Eta],
    [.Tau, .Iota],
    [.Epsilon, .Sigma, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Theta, .Eta],
    [.Omicron, .Mu, .Omicron, .Iota, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Sigma, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Psi, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_40_pair : verseCount .Greek v0_40 = 113 ∧ verseTotal .Greek v0_40 = 13513 := ⟨rfl, rfl⟩

/-- 1 John 3:3 (Pym 67, 8161). -/
def v0_41 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Gamma, .Nu, .Iota, .Zeta, .Epsilon, .Iota],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_41_pair : verseCount .Greek v0_41 = 67 ∧ verseTotal .Greek v0_41 = 8161 := ⟨rfl, rfl⟩

/-- 1 John 3:4 (Pym 61, 4245). -/
def v0_42 : VerseOf .Greek := [
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Pi, .Omicron, .Iota, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Nu, .Omicron, .Mu, .Iota, .Alpha, .Nu],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Alpha, .Nu, .Omicron, .Mu, .Iota, .Alpha]
  ]
theorem v0_42_pair : verseCount .Greek v0_42 = 61 ∧ verseTotal .Greek v0_42 = 4245 := ⟨rfl, rfl⟩

/-- 1 John 3:5 (Pym 69, 7058). -/
def v0_43 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Theta, .Eta],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Rho, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_43_pair : verseCount .Greek v0_43 = 69 ∧ verseTotal .Greek v0_43 = 7058 := ⟨rfl, rfl⟩

/-- 1 John 3:6 (Pym 71, 11229). -/
def v0_44 : VerseOf .Greek := [
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Omicron, .Upsilon, .Chi],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Alpha, .Nu, .Epsilon, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Alpha, .Nu, .Omega, .Nu],
    [.Omicron, .Upsilon, .Chi],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Gamma, .Nu, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_44_pair : verseCount .Greek v0_44 = 71 ∧ verseTotal .Greek v0_44 = 11229 := ⟨rfl, rfl⟩

/-- 1 John 3:7 (Pym 79, 7967). -/
def v0_45 : VerseOf .Greek := [
    [.Tau, .Epsilon, .Kappa, .Nu, .Iota, .Alpha],
    [.Mu, .Eta, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Lambda, .Alpha, .Nu, .Alpha, .Tau, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Pi, .Omicron, .Iota, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_45_pair : verseCount .Greek v0_45 = 79 ∧ verseTotal .Greek v0_45 = 7967 := ⟨rfl, rfl⟩

/-- 1 John 3:8 (Pym 116, 13526). -/
def v0_46 : VerseOf .Greek := [
    [.Omicron],
    [.Pi, .Omicron, .Iota, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Pi],
    [.Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Omicron],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Alpha, .Nu, .Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Theta, .Eta],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Lambda, .Upsilon, .Sigma, .Eta],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .Upsilon]
  ]
theorem v0_46_pair : verseCount .Greek v0_46 = 116 ∧ verseTotal .Greek v0_46 = 13526 := ⟨rfl, rfl⟩

/-- 1 John 3:9 (Pym 109, 10829). -/
def v0_47 : VerseOf .Greek := [
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Gamma, .Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Nu],
    [.Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Alpha, .Nu, .Epsilon, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v0_47_pair : verseCount .Greek v0_47 = 109 ∧ verseTotal .Greek v0_47 = 10829 := ⟨rfl, rfl⟩

/-- 1 John 3:10 (Pym 119, 15044). -/
def v0_48 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .Upsilon],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Mu, .Eta],
    [.Pi, .Omicron, .Iota, .Omega, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Mu, .Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_48_pair : verseCount .Greek v0_48 = 119 ∧ verseTotal .Greek v0_48 = 15044 := ⟨rfl, rfl⟩

/-- 1 John 3:11 (Pym 56, 5577). -/
def v0_49 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha],
    [.Eta, .Nu],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Pi],
    [.Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Mu, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_49_pair : verseCount .Greek v0_49 = 56 ∧ verseTotal .Greek v0_49 = 5577 := ⟨rfl, rfl⟩

/-- 1 John 3:12 (Pym 122, 15014). -/
def v0_50 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Phi, .Alpha, .Xi, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Phi, .Alpha, .Xi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Alpha],
    [.Eta, .Nu],
    [.Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Alpha]
  ]
theorem v0_50_pair : verseCount .Greek v0_50 = 122 ∧ verseTotal .Greek v0_50 = 15014 := ⟨rfl, rfl⟩

/-- 1 John 3:13 (Pym 36, 3027). -/
def v0_51 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Epsilon, .Iota],
    [.Mu, .Iota, .Sigma, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal]
  ]
theorem v0_51_pair : verseCount .Greek v0_51 = 36 ∧ verseTotal .Greek v0_51 = 3027 := ⟨rfl, rfl⟩

/-- 1 John 3:14 (Pym 97, 11385). -/
def v0_52 : VerseOf .Greek := [
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha, .Beta, .Epsilon, .Beta, .Eta, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Mu, .Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Nu],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omega]
  ]
theorem v0_52_pair : verseCount .Greek v0_52 = 97 ∧ verseTotal .Greek v0_52 = 11385 := ⟨rfl, rfl⟩

/-- 1 John 3:15 (Pym 102, 14327). -/
def v0_53 : VerseOf .Greek := [
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Mu, .Iota, .Sigma, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Kappa, .Tau, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Kappa, .Tau, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu]
  ]
theorem v0_53_pair : verseCount .Greek v0_53 = 102 ∧ verseTotal .Greek v0_53 = 14327 := ⟨rfl, rfl⟩

/-- 1 John 3:16 (Pym 107, 15693). -/
def v0_54 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Gamma, .Nu, .Omega, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Eta, .Mu, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Theta, .Eta, .Kappa, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Omicron, .Mu, .Epsilon, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Psi, .Upsilon, .Chi, .Alpha, .SigmaFinal],
    [.Theta, .Epsilon, .Iota, .Nu, .Alpha, .Iota]
  ]
theorem v0_54_pair : verseCount .Greek v0_54 = 107 ∧ verseTotal .Greek v0_54 = 15693 := ⟨rfl, rfl⟩

/-- 1 John 3:17 (Pym 117, 16150). -/
def v0_55 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Delta],
    [.Alpha, .Nu],
    [.Epsilon, .Chi, .Eta],
    [.Tau, .Omicron, .Nu],
    [.Beta, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Omega, .Rho, .Eta],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Lambda, .Epsilon, .Iota, .Sigma, .Eta],
    [.Tau, .Alpha],
    [.Sigma, .Pi, .Lambda, .Alpha, .Gamma, .Chi, .Nu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Omega, .SigmaFinal],
    [.Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_55_pair : verseCount .Greek v0_55 = 117 ∧ verseTotal .Greek v0_55 = 16150 := ⟨rfl, rfl⟩

/-- 1 John 3:18 (Pym 52, 5043). -/
def v0_56 : VerseOf .Greek := [
    [.Tau, .Epsilon, .Kappa, .Nu, .Iota, .Alpha],
    [.Mu, .Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Mu, .Epsilon, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Tau, .Eta],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Eta],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha]
  ]
theorem v0_56_pair : verseCount .Greek v0_56 = 52 ∧ verseTotal .Greek v0_56 = 5043 := ⟨rfl, rfl⟩

/-- 1 John 3:19 (Pym 76, 8243). -/
def v0_57 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Gamma, .Nu, .Omega, .Sigma, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Iota, .Sigma, .Omicron, .Mu, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Nu],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_57_pair : verseCount .Greek v0_57 = 76 ∧ verseTotal .Greek v0_57 = 8243 := ⟨rfl, rfl⟩

/-- 1 John 3:20 (Pym 77, 8405). -/
def v0_58 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Eta],
    [.Eta, .Mu, .Omega, .Nu],
    [.Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha]
  ]
theorem v0_58_pair : verseCount .Greek v0_58 = 77 ∧ verseTotal .Greek v0_58 = 8405 := ⟨rfl, rfl⟩

/-- 1 John 3:21 (Pym 61, 5356). -/
def v0_59 : VerseOf .Greek := [
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Eta],
    [.Eta, .Mu, .Omega, .Nu],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu]
  ]
theorem v0_59_pair : verseCount .Greek v0_59 = 61 ∧ verseTotal .Greek v0_59 = 5356 := ⟨rfl, rfl⟩

/-- 1 John 3:22 (Pym 88, 10485). -/
def v0_60 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Alpha, .Nu],
    [.Alpha, .Iota, .Tau, .Omega, .Mu, .Epsilon, .Nu],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Omicron, .Mu, .Epsilon, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Alpha],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu]
  ]
theorem v0_60_pair : verseCount .Greek v0_60 = 88 ∧ verseTotal .Greek v0_60 = 10485 := ⟨rfl, rfl⟩

/-- 1 John 3:23 (Pym 112, 16243). -/
def v0_61 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Mu, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta, .Nu],
    [.Eta, .Mu, .Iota, .Nu]
  ]
theorem v0_61_pair : verseCount .Greek v0_61 = 112 ∧ verseTotal .Greek v0_61 = 16243 := ⟨rfl, rfl⟩

/-- 1 John 3:24 (Pym 109, 15171). -/
def v0_62 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Tau, .Eta, .Rho, .Omega, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omicron, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Eta, .Mu, .Iota, .Nu],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu]
  ]
theorem v0_62_pair : verseCount .Greek v0_62 = 109 ∧ verseTotal .Greek v0_62 = 15171 := ⟨rfl, rfl⟩

/-- 1 John 4:1 (Pym 118, 11525). -/
def v0_63 : VerseOf .Greek := [
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota],
    [.Mu, .Eta],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Alpha, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Alpha, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu]
  ]
theorem v0_63_pair : verseCount .Greek v0_63 = 118 ∧ verseTotal .Greek v0_63 = 11525 := ⟨rfl, rfl⟩

/-- 1 John 4:2 (Pym 92, 11744). -/
def v0_64 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Omicron],
    [.Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Epsilon, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Omicron, .Tau, .Alpha],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_64_pair : verseCount .Greek v0_64 = 92 ∧ verseTotal .Greek v0_64 = 11744 := ⟨rfl, rfl⟩

/-- 1 John 4:3 (Pym 120, 14860). -/
def v0_65 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Omicron],
    [.Mu, .Eta],
    [.Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Tau, .Iota, .Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Omicron],
    [.Alpha, .Kappa, .Eta, .Kappa, .Omicron, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta, .Delta, .Eta]
  ]
theorem v0_65_pair : verseCount .Greek v0_65 = 120 ∧ verseTotal .Greek v0_65 = 14860 := ⟨rfl, rfl⟩

/-- 1 John 4:4 (Pym 75, 9546). -/
def v0_66 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Tau, .Epsilon, .Kappa, .Nu, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Epsilon, .Nu, .Iota, .Kappa, .Eta, .Kappa, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Eta],
    [.Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega]
  ]
theorem v0_66_pair : verseCount .Greek v0_66 = 75 ∧ verseTotal .Greek v0_66 = 9546 := ⟨rfl, rfl⟩

/-- 1 John 4:5 (Pym 69, 8950). -/
def v0_67 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota]
  ]
theorem v0_67_pair : verseCount .Greek v0_67 = 69 ∧ verseTotal .Greek v0_67 = 8950 := ⟨rfl, rfl⟩

/-- 1 John 4:6 (Pym 134, 16686). -/
def v0_68 : VerseOf .Greek := [
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Omicron],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omicron, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Lambda, .Alpha, .Nu, .Eta, .SigmaFinal]
  ]
theorem v0_68_pair : verseCount .Greek v0_68 = 134 ∧ verseTotal .Greek v0_68 = 16686 := ⟨rfl, rfl⟩

/-- 1 John 4:7 (Pym 97, 9261). -/
def v0_69 : VerseOf .Greek := [
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Mu, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu]
  ]
theorem v0_69_pair : verseCount .Greek v0_69 = 97 ∧ verseTotal .Greek v0_69 = 9261 := ⟨rfl, rfl⟩

/-- 1 John 4:8 (Pym 41, 4347). -/
def v0_70 : VerseOf .Greek := [
    [.Omicron],
    [.Mu, .Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Nu, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_70_pair : verseCount .Greek v0_70 = 41 ∧ verseTotal .Greek v0_70 = 4347 := ⟨rfl, rfl⟩

/-- 1 John 4:9 (Pym 105, 12625). -/
def v0_71 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Theta, .Eta],
    [.Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Omicron, .Nu, .Omicron, .Gamma, .Epsilon, .Nu, .Eta],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Alpha, .Lambda, .Kappa, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Zeta, .Eta, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_71_pair : verseCount .Greek v0_71 = 105 ∧ verseTotal .Greek v0_71 = 12625 := ⟨rfl, rfl⟩

/-- 1 John 4:10 (Pym 120, 13874). -/
def v0_72 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Omicron, .Upsilon, .Chi],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Epsilon, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Iota, .Lambda, .Alpha, .Sigma, .Mu, .Omicron, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Omega, .Nu],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_72_pair : verseCount .Greek v0_72 = 120 ∧ verseTotal .Greek v0_72 = 13874 := ⟨rfl, rfl⟩

/-- 1 John 4:11 (Pym 63, 5195). -/
def v0_73 : VerseOf .Greek := [
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota],
    [.Epsilon, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Epsilon, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Omicron, .Mu, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha, .Nu]
  ]
theorem v0_73_pair : verseCount .Greek v0_73 = 63 ∧ verseTotal .Greek v0_73 = 5195 := ⟨rfl, rfl⟩

/-- 1 John 4:12 (Pym 96, 8810). -/
def v0_74 : VerseOf .Greek := [
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omega, .Pi, .Omicron, .Tau, .Epsilon],
    [.Tau, .Epsilon, .Theta, .Epsilon, .Alpha, .Tau, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Mu, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Tau, .Epsilon, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omega, .Mu, .Epsilon, .Nu, .Eta],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_74_pair : verseCount .Greek v0_74 = 96 ∧ verseTotal .Greek v0_74 = 8810 := ⟨rfl, rfl⟩

/-- 1 John 4:13 (Pym 80, 11022). -/
def v0_75 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omicron, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Mu, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu]
  ]
theorem v0_75_pair : verseCount .Greek v0_75 = 80 ∧ verseTotal .Greek v0_75 = 11022 := ⟨rfl, rfl⟩

/-- 1 John 4:14 (Pym 72, 7766). -/
def v0_76 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Epsilon, .Theta, .Epsilon, .Alpha, .Mu, .Epsilon, .Theta, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Alpha, .Lambda, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_76_pair : verseCount .Greek v0_76 = 72 ∧ verseTotal .Greek v0_76 = 7766 := ⟨rfl, rfl⟩

/-- 1 John 4:15 (Pym 71, 9653). -/
def v0_77 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Eta],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v0_77_pair : verseCount .Greek v0_77 = 71 ∧ verseTotal .Greek v0_77 = 9653 := ⟨rfl, rfl⟩

/-- 1 John 4:16 (Pym 123, 10835). -/
def v0_78 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Gamma, .Nu, .Omega, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu],
    [.Eta, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota]
  ]
theorem v0_78_pair : verseCount .Greek v0_78 = 123 ∧ verseTotal .Greek v0_78 = 10835 := ⟨rfl, rfl⟩

/-- 1 John 4:17 (Pym 115, 16299). -/
def v0_79 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Tau, .Epsilon, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omega, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Mu, .Epsilon, .Theta],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega]
  ]
theorem v0_79_pair : verseCount .Greek v0_79 = 115 ∧ verseTotal .Greek v0_79 = 16299 := ⟨rfl, rfl⟩

/-- 1 John 4:18 (Pym 109, 11392). -/
def v0_80 : VerseOf .Greek := [
    [.Phi, .Omicron, .Beta, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Alpha, .Lambda, .Lambda],
    [.Eta],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Epsilon, .Xi, .Omega],
    [.Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Phi, .Omicron, .Beta, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Phi, .Omicron, .Beta, .Omicron, .SigmaFinal],
    [.Kappa, .Omicron, .Lambda, .Alpha, .Sigma, .Iota, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Tau, .Epsilon, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omega, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta]
  ]
theorem v0_80_pair : verseCount .Greek v0_80 = 109 ∧ verseTotal .Greek v0_80 = 11392 := ⟨rfl, rfl⟩

/-- 1 John 4:19 (Pym 39, 4748). -/
def v0_81 : VerseOf .Greek := [
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Epsilon, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_81_pair : verseCount .Greek v0_81 = 39 ∧ verseTotal .Greek v0_81 = 4748 := ⟨rfl, rfl⟩

/-- 1 John 4:20 (Pym 129, 16012). -/
def v0_82 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Eta],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Iota, .Sigma, .Eta],
    [.Psi, .Epsilon, .Upsilon, .Sigma, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Nu],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Omicron, .Nu],
    [.Omicron, .Upsilon, .Chi],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Epsilon, .Nu],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha, .Nu]
  ]
theorem v0_82_pair : verseCount .Greek v0_82 = 129 ∧ verseTotal .Greek v0_82 = 16012 := ⟨rfl, rfl⟩

/-- 1 John 4:21 (Pym 72, 7971). -/
def v0_83 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta, .Nu],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Omicron],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_83_pair : verseCount .Greek v0_83 = 72 ∧ verseTotal .Greek v0_83 = 7971 := ⟨rfl, rfl⟩

/-- 1 John 5:1 (Pym 109, 11810). -/
def v0_84 : VerseOf .Greek := [
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Alpha],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_84_pair : verseCount .Greek v0_84 = 109 ∧ verseTotal .Greek v0_84 = 11810 := ⟨rfl, rfl⟩

/-- 1 John 5:2 (Pym 86, 11833). -/
def v0_85 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omicron, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Mu, .Epsilon, .Nu],
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Omega, .Mu, .Epsilon, .Nu]
  ]
theorem v0_85_pair : verseCount .Greek v0_85 = 86 ∧ verseTotal .Greek v0_85 = 11833 := ⟨rfl, rfl⟩

/-- 1 John 5:3 (Pym 82, 8998). -/
def v0_86 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .Rho, .Omega, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Rho, .Epsilon, .Iota, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v0_86_pair : verseCount .Greek v0_86 = 82 ∧ verseTotal .Greek v0_86 = 8998 := ⟨rfl, rfl⟩

/-- 1 John 5:4 (Pym 88, 7925). -/
def v0_87 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Gamma, .Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Nu, .Iota, .Kappa, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Nu, .Iota, .Kappa, .Eta],
    [.Eta],
    [.Nu, .Iota, .Kappa, .Eta, .Sigma, .Alpha, .Sigma, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_87_pair : verseCount .Greek v0_87 = 88 ∧ verseTotal .Greek v0_87 = 7925 := ⟨rfl, rfl⟩

/-- 1 John 5:5 (Pym 64, 8769). -/
def v0_88 : VerseOf .Greek := [
    [.Tau, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Nu, .Iota, .Kappa, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Omicron],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_88_pair : verseCount .Greek v0_88 = 64 ∧ verseTotal .Greek v0_88 = 8769 := ⟨rfl, rfl⟩

/-- 1 John 5:6 (Pym 140, 18034). -/
def v0_89 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Delta, .Iota],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Upsilon, .Delta, .Alpha, .Tau, .Iota],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Upsilon, .Delta, .Alpha, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Upsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha]
  ]
theorem v0_89_pair : verseCount .Greek v0_89 = 140 ∧ verseTotal .Greek v0_89 = 18034 := ⟨rfl, rfl⟩

/-- 1 John 5:7 (Pym 27, 3316). -/
def v0_90 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_90_pair : verseCount .Greek v0_90 = 27 ∧ verseTotal .Greek v0_90 = 3316 := ⟨rfl, rfl⟩

/-- 1 John 5:8 (Pym 48, 4745). -/
def v0_91 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Upsilon, .Delta, .Omega, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v0_91_pair : verseCount .Greek v0_91 = 48 ∧ verseTotal .Greek v0_91 = 4745 := ⟨rfl, rfl⟩

/-- 1 John 5:9 (Pym 121, 16728). -/
def v0_92 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Tau, .Eta, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Omicron, .Mu, .Epsilon, .Nu],
    [.Eta],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Epsilon, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Kappa, .Epsilon, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_92_pair : verseCount .Greek v0_92 = 121 ∧ verseTotal .Greek v0_92 = 16728 := ⟨rfl, rfl⟩

/-- 1 John 5:10 (Pym 151, 22636). -/
def v0_93 : VerseOf .Greek := [
    [.Omicron],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Tau, .Eta, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Mu, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Psi, .Epsilon, .Upsilon, .Sigma, .Tau, .Eta, .Nu],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Eta, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Pi, .Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha, .Nu],
    [.Eta, .Nu],
    [.Mu, .Epsilon, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Kappa, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_93_pair : verseCount .Greek v0_93 = 151 ∧ verseTotal .Greek v0_93 = 22636 := ⟨rfl, rfl⟩

/-- 1 John 5:11 (Pym 78, 11511). -/
def v0_94 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Eta],
    [.Zeta, .Omega, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Upsilon, .Iota, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_94_pair : verseCount .Greek v0_94 = 78 ∧ verseTotal .Greek v0_94 = 11511 := ⟨rfl, rfl⟩

/-- 1 John 5:12 (Pym 58, 10428). -/
def v0_95 : VerseOf .Greek := [
    [.Omicron],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Tau, .Eta, .Nu],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Omicron],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Epsilon, .Iota]
  ]
theorem v0_95_pair : verseCount .Greek v0_95 = 58 ∧ verseTotal .Greek v0_95 = 10428 := ⟨rfl, rfl⟩

/-- 1 John 5:13 (Pym 82, 11881). -/
def v0_96 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Gamma, .Rho, .Alpha, .Psi, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Iota, .Delta, .Eta, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_96_pair : verseCount .Greek v0_96 = 82 ∧ verseTotal .Greek v0_96 = 11881 := ⟨rfl, rfl⟩

/-- 1 John 5:14 (Pym 81, 9184). -/
def v0_97 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha],
    [.Eta, .Nu],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota],
    [.Alpha, .Iota, .Tau, .Omega, .Mu, .Epsilon, .Theta, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_97_pair : verseCount .Greek v0_97 = 81 ∧ verseTotal .Greek v0_97 = 9184 := ⟨rfl, rfl⟩

/-- 1 John 5:15 (Pym 80, 7320). -/
def v0_98 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Omicron],
    [.Epsilon, .Alpha, .Nu],
    [.Alpha, .Iota, .Tau, .Omega, .Mu, .Epsilon, .Theta, .Alpha],
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Tau, .Alpha],
    [.Alpha, .Iota, .Tau, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Alpha],
    [.Eta, .Tau, .Eta, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_98_pair : verseCount .Greek v0_98 = 80 ∧ verseTotal .Greek v0_98 = 7320 := ⟨rfl, rfl⟩

/-- 1 John 5:16 (Pym 158, 17199). -/
def v0_99 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Iota, .Delta, .Eta],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Alpha, .Nu, .Omicron, .Nu, .Tau, .Alpha],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Tau, .Eta, .Sigma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Alpha, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Eta],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Rho, .Omega, .Tau, .Eta, .Sigma, .Eta]
  ]
theorem v0_99_pair : verseCount .Greek v0_99 = 158 ∧ verseTotal .Greek v0_99 = 17199 := ⟨rfl, rfl⟩

/-- 1 John 5:17 (Pym 50, 3796). -/
def v0_100 : VerseOf .Greek := [
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Alpha, .Delta, .Iota, .Kappa, .Iota, .Alpha],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Nu]
  ]
theorem v0_100_pair : verseCount .Greek v0_100 = 50 ∧ verseTotal .Greek v0_100 = 3796 := ⟨rfl, rfl⟩

/-- 1 John 5:18 (Pym 105, 10868). -/
def v0_101 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Gamma, .Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Chi],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Alpha, .Nu, .Epsilon, .Iota],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron],
    [.Gamma, .Epsilon, .Nu, .Nu, .Eta, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Eta, .Rho, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Chi],
    [.Alpha, .Pi, .Tau, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_101_pair : verseCount .Greek v0_101 = 105 ∧ verseTotal .Greek v0_101 = 10868 := ⟨rfl, rfl⟩

/-- 1 John 5:19 (Pym 54, 5819). -/
def v0_102 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omega],
    [.Kappa, .Epsilon, .Iota, .Tau, .Alpha, .Iota]
  ]
theorem v0_102_pair : verseCount .Greek v0_102 = 54 ∧ verseTotal .Greek v0_102 = 5819 := ⟨rfl, rfl⟩

/-- 1 John 5:20 (Pym 152, 19478). -/
def v0_103 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Eta, .Kappa, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Delta, .Iota, .Alpha, .Nu, .Omicron, .Iota, .Alpha, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omega, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Iota, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Lambda, .Eta, .Theta, .Iota, .Nu, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Upsilon, .Iota, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Alpha, .Lambda, .Eta, .Theta, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Zeta, .Omega, .Eta],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .SigmaFinal]
  ]
theorem v0_103_pair : verseCount .Greek v0_103 = 152 ∧ verseTotal .Greek v0_103 = 19478 := ⟨rfl, rfl⟩

/-- 1 John 5:21 (Pym 32, 5390). -/
def v0_104 : VerseOf .Greek := [
    [.Tau, .Epsilon, .Kappa, .Nu, .Iota, .Alpha],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Xi, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Omega, .Nu]
  ]
theorem v0_104_pair : verseCount .Greek v0_104 = 32 ∧ verseTotal .Greek v0_104 = 5390 := ⟨rfl, rfl⟩
