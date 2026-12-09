/-!
# The Tapestry — NT 25-3Jn, part 1 of 1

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


/-- 3 John 1:1 (Pym 44, 6571). -/
def v0_0 : VerseOf .Greek := [
    [.Omicron],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Iota, .Omega],
    [.Tau, .Omega],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omega],
    [.Omicron, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega],
    [.Epsilon, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha]
  ]
theorem v0_0_pair : verseCount .Greek v0_0 = 44 ∧ verseTotal .Greek v0_0 = 6571 := ⟨rfl, rfl⟩

/-- 3 John 1:2 (Pym 70, 9620). -/
def v0_1 : VerseOf .Greek := [
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Epsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Upsilon, .Chi, .Omicron, .Mu, .Alpha, .Iota],
    [.Sigma, .Epsilon],
    [.Epsilon, .Upsilon, .Omicron, .Delta, .Omicron, .Upsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Gamma, .Iota, .Alpha, .Iota, .Nu, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Upsilon, .Omicron, .Delta, .Omicron, .Upsilon, .Tau, .Alpha, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Eta],
    [.Psi, .Upsilon, .Chi, .Eta]
  ]
theorem v0_1_pair : verseCount .Greek v0_1 = 70 ∧ verseTotal .Greek v0_1 = 9620 := ⟨rfl, rfl⟩

/-- 3 John 1:3 (Pym 82, 10293). -/
def v0_2 : VerseOf .Greek := [
    [.Epsilon, .Chi, .Alpha, .Rho, .Eta, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Lambda, .Iota, .Alpha, .Nu],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Eta],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Sigma, .Upsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_2_pair : verseCount .Greek v0_2 = 82 ∧ verseTotal .Greek v0_2 = 10293 := ⟨rfl, rfl⟩

/-- 3 John 1:4 (Pym 68, 9054). -/
def v0_3 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Iota, .Zeta, .Omicron, .Tau, .Epsilon, .Rho, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omega],
    [.Chi, .Alpha, .Rho, .Alpha, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omega],
    [.Tau, .Alpha],
    [.Epsilon, .Mu, .Alpha],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Alpha]
  ]
theorem v0_3_pair : verseCount .Greek v0_3 = 68 ∧ verseTotal .Greek v0_3 = 9054 := ⟨rfl, rfl⟩

/-- 3 John 1:5 (Pym 58, 6277). -/
def v0_4 : VerseOf .Greek := [
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Epsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Sigma, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Xi, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_4_pair : verseCount .Greek v0_4 = 58 ∧ verseTotal .Greek v0_4 = 6277 := ⟨rfl, rfl⟩

/-- 3 John 1:6 (Pym 76, 9820). -/
def v0_5 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Epsilon, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Sigma, .Alpha, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Pi, .Epsilon, .Mu, .Psi, .Alpha, .SigmaFinal],
    [.Alpha, .Xi, .Iota, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_5_pair : verseCount .Greek v0_5 = 76 ∧ verseTotal .Greek v0_5 = 9820 := ⟨rfl, rfl⟩

/-- 3 John 1:7 (Pym 54, 5593). -/
def v0_6 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Theta, .Nu, .Iota, .Kappa, .Omega, .Nu]
  ]
theorem v0_6_pair : verseCount .Greek v0_6 = 54 ∧ verseTotal .Greek v0_6 = 5593 := ⟨rfl, rfl⟩

/-- 3 John 1:8 (Pym 70, 7281). -/
def v0_7 : VerseOf .Greek := [
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Omicron, .Mu, .Epsilon, .Nu],
    [.Upsilon, .Pi, .Omicron, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Rho, .Gamma, .Omicron, .Iota],
    [.Gamma, .Iota, .Nu, .Omega, .Mu, .Epsilon, .Theta, .Alpha],
    [.Tau, .Eta],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha]
  ]
theorem v0_7_pair : verseCount .Greek v0_7 = 70 ∧ verseTotal .Greek v0_7 = 7281 := ⟨rfl, rfl⟩

/-- 3 John 1:9 (Pym 65, 9505). -/
def v0_8 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Rho, .Alpha, .Psi, .Alpha],
    [.Tau, .Iota],
    [.Tau, .Eta],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron],
    [.Phi, .Iota, .Lambda, .Omicron, .Pi, .Rho, .Omega, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Delta, .Iota, .Omicron, .Tau, .Rho, .Epsilon, .Phi, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Iota, .Delta, .Epsilon, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_8_pair : verseCount .Greek v0_8 = 65 ∧ verseTotal .Greek v0_8 = 9505 := ⟨rfl, rfl⟩

/-- 3 John 1:10 (Pym 170, 20751). -/
def v0_9 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Lambda, .Theta, .Omega],
    [.Upsilon, .Pi, .Omicron, .Mu, .Nu, .Eta, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Alpha],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Iota, .SigmaFinal],
    [.Phi, .Lambda, .Upsilon, .Alpha, .Rho, .Omega, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Alpha, .Rho, .Kappa, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Delta, .Epsilon, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Omega, .Lambda, .Upsilon, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Iota]
  ]
theorem v0_9_pair : verseCount .Greek v0_9 = 170 ∧ verseTotal .Greek v0_9 = 20751 := ⟨rfl, rfl⟩

/-- 3 John 1:11 (Pym 85, 8907). -/
def v0_10 : VerseOf .Greek := [
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Epsilon],
    [.Mu, .Eta],
    [.Mu, .Iota, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Omicron],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Pi, .Omicron, .Iota, .Omega, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Pi, .Omicron, .Iota, .Omega, .Nu],
    [.Omicron, .Upsilon, .Chi],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu]
  ]
theorem v0_10_pair : verseCount .Greek v0_10 = 85 ∧ verseTotal .Greek v0_10 = 8907 := ⟨rfl, rfl⟩

/-- 3 John 1:12 (Pym 107, 11852). -/
def v0_11 : VerseOf .Greek := [
    [.Delta, .Eta, .Mu, .Eta, .Tau, .Rho, .Iota, .Omega],
    [.Mu, .Epsilon, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Tau, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota, .Delta, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Eta],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha],
    [.Eta, .Mu, .Omega, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Eta, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_11_pair : verseCount .Greek v0_11 = 107 ∧ verseTotal .Greek v0_11 = 11852 := ⟨rfl, rfl⟩

/-- 3 John 1:13 (Pym 58, 5369). -/
def v0_12 : VerseOf .Greek := [
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Iota, .Chi, .Omicron, .Nu],
    [.Gamma, .Rho, .Alpha, .Psi, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Delta, .Iota, .Alpha],
    [.Mu, .Epsilon, .Lambda, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Lambda, .Alpha, .Mu, .Omicron, .Upsilon],
    [.Sigma, .Omicron, .Iota],
    [.Gamma, .Rho, .Alpha, .Phi, .Epsilon, .Iota, .Nu]
  ]
theorem v0_12_pair : verseCount .Greek v0_12 = 58 ∧ verseTotal .Greek v0_12 = 5369 := ⟨rfl, rfl⟩

/-- 3 John 1:14 (Pym 47, 4781). -/
def v0_13 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Pi, .Iota, .Zeta, .Omega],
    [.Delta, .Epsilon],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Sigma, .Epsilon],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Omicron, .Mu, .Epsilon, .Nu]
  ]
theorem v0_13_pair : verseCount .Greek v0_13 = 47 ∧ verseTotal .Greek v0_13 = 4781 := ⟨rfl, rfl⟩

/-- 3 John 1:15 (Pym 53, 5577). -/
def v0_14 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Sigma, .Omicron, .Iota],
    [.Alpha, .Sigma, .Pi, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Sigma, .Epsilon],
    [.Omicron, .Iota],
    [.Phi, .Iota, .Lambda, .Omicron, .Iota],
    [.Alpha, .Sigma, .Pi, .Alpha, .Zeta, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Phi, .Iota, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha]
  ]
theorem v0_14_pair : verseCount .Greek v0_14 = 53 ∧ verseTotal .Greek v0_14 = 5577 := ⟨rfl, rfl⟩
