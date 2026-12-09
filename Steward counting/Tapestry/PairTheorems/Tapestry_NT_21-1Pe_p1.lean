/-!
# The Tapestry — NT 21-1Pe, part 1 of 1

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


/-- 1 Peter 1:1 (Pym 98, 9206). -/
def v0_0 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Kappa, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Pi, .Iota, .Delta, .Eta, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Sigma, .Pi, .Omicron, .Rho, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Nu, .Tau, .Omicron, .Upsilon],
    [.Gamma, .Alpha, .Lambda, .Alpha, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Pi, .Pi, .Alpha, .Delta, .Omicron, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Iota, .Theta, .Upsilon, .Nu, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_0_pair : verseCount .Greek v0_0 = 98 ∧ verseTotal .Greek v0_0 = 9206 := ⟨rfl, rfl⟩

/-- 1 Peter 1:2 (Pym 110, 12094). -/
def v0_1 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Gamma, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Iota, .Alpha, .Sigma, .Mu, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Kappa, .Omicron, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Rho, .Alpha, .Nu, .Tau, .Iota, .Sigma, .Mu, .Omicron, .Nu],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Pi, .Lambda, .Eta, .Theta, .Upsilon, .Nu, .Theta, .Epsilon, .Iota, .Eta]
  ]
theorem v0_1_pair : verseCount .Greek v0_1 = 110 ∧ verseTotal .Greek v0_1 = 12094 := ⟨rfl, rfl⟩

/-- 1 Peter 1:3 (Pym 129, 17230). -/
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
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Pi, .Omicron, .Lambda, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Epsilon, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Alpha],
    [.Zeta, .Omega, .Sigma, .Alpha, .Nu],
    [.Delta, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu]
  ]
theorem v0_2_pair : verseCount .Greek v0_2 = 129 ∧ verseTotal .Greek v0_2 = 17230 := ⟨rfl, rfl⟩

/-- 1 Peter 1:4 (Pym 73, 5578). -/
def v0_3 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Iota, .Alpha, .Nu],
    [.Alpha, .Phi, .Theta, .Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Mu, .Iota, .Alpha, .Nu, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Alpha, .Nu, .Tau, .Omicron, .Nu],
    [.Tau, .Epsilon, .Tau, .Eta, .Rho, .Eta, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_3_pair : verseCount .Greek v0_3 = 73 ∧ verseTotal .Greek v0_3 = 5578 := ⟨rfl, rfl⟩

/-- 1 Peter 1:5 (Pym 84, 12273). -/
def v0_4 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Phi, .Rho, .Omicron, .Upsilon, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .Nu],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Eta, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Phi, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota, .Rho, .Omega],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omega]
  ]
theorem v0_4_pair : verseCount .Greek v0_4 = 84 ∧ verseTotal .Greek v0_4 = 12273 := ⟨rfl, rfl⟩

/-- 1 Peter 1:6 (Pym 60, 4291). -/
def v0_5 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Omega],
    [.Alpha, .Gamma, .Alpha, .Lambda, .Lambda, .Iota, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omicron, .Nu],
    [.Alpha, .Rho, .Tau, .Iota],
    [.Epsilon, .Iota],
    [.Delta, .Epsilon, .Omicron, .Nu],
    [.Lambda, .Upsilon, .Pi, .Eta, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Omicron, .Iota, .Kappa, .Iota, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Mu, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_5_pair : verseCount .Greek v0_5 = 60 ∧ verseTotal .Greek v0_5 = 4291 := ⟨rfl, rfl⟩

/-- 1 Peter 1:7 (Pym 140, 16413). -/
def v0_6 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Tau, .Omicron],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Iota, .Omicron, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Upsilon, .Tau, .Iota, .Mu, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Chi, .Rho, .Upsilon, .Sigma, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Lambda, .Lambda, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Upsilon, .Rho, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Theta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Iota, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Mu, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Psi, .Epsilon, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_6_pair : verseCount .Greek v0_6 = 140 ∧ verseTotal .Greek v0_6 = 16413 := ⟨rfl, rfl⟩

/-- 1 Peter 1:8 (Pym 88, 8303). -/
def v0_7 : VerseOf .Greek := [
    [.Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Nu],
    [.Alpha, .Rho, .Tau, .Iota],
    [.Mu, .Eta],
    [.Omicron, .Rho, .Omega, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Gamma, .Alpha, .Lambda, .Lambda, .Iota, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Chi, .Alpha, .Rho, .Alpha],
    [.Alpha, .Nu, .Epsilon, .Kappa, .Lambda, .Alpha, .Lambda, .Eta, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Delta, .Omicron, .Xi, .Alpha, .Sigma, .Mu, .Epsilon, .Nu, .Eta]
  ]
theorem v0_7_pair : verseCount .Greek v0_7 = 88 ∧ verseTotal .Greek v0_7 = 8303 := ⟨rfl, rfl⟩

/-- 1 Peter 1:9 (Pym 45, 8779). -/
def v0_8 : VerseOf .Greek := [
    [.Kappa, .Omicron, .Mu, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron],
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .Nu],
    [.Psi, .Upsilon, .Chi, .Omega, .Nu]
  ]
theorem v0_8_pair : verseCount .Greek v0_8 = 45 ∧ verseTotal .Greek v0_8 = 8779 := ⟨rfl, rfl⟩

/-- 1 Peter 1:10 (Pym 83, 9788). -/
def v0_9 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Eta, .SigmaFinal],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Zeta, .Eta, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Eta, .Rho, .Alpha, .Upsilon, .Nu, .Eta, .Sigma, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_9_pair : verseCount .Greek v0_9 = 83 ∧ verseTotal .Greek v0_9 = 9788 := ⟨rfl, rfl⟩

/-- 1 Peter 1:11 (Pym 113, 13182). -/
def v0_10 : VerseOf .Greek := [
    [.Epsilon, .Rho, .Alpha, .Upsilon, .Nu, .Omega, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Eta],
    [.Pi, .Omicron, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Nu],
    [.Epsilon, .Delta, .Eta, .Lambda, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Tau, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Theta, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Delta, .Omicron, .Xi, .Alpha, .SigmaFinal]
  ]
theorem v0_10_pair : verseCount .Greek v0_10 = 113 ∧ verseTotal .Greek v0_10 = 13182 := ⟨rfl, rfl⟩

/-- 1 Peter 1:12 (Pym 149, 17025). -/
def v0_11 : VerseOf .Greek := [
    [.Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Alpha, .Lambda, .Upsilon, .Phi, .Theta, .Eta],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Chi],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Eta, .Kappa, .Omicron, .Nu, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Alpha],
    [.Nu, .Upsilon, .Nu],
    [.Alpha, .Nu, .Eta, .Gamma, .Gamma, .Epsilon, .Lambda, .Eta],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Gamma, .Iota, .Omega],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Alpha, .Lambda, .Epsilon, .Nu, .Tau, .Iota],
    [.Alpha, .Pi],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Upsilon, .Psi, .Alpha, .Iota]
  ]
theorem v0_11_pair : verseCount .Greek v0_11 = 149 ∧ verseTotal .Greek v0_11 = 17025 := ⟨rfl, rfl⟩

/-- 1 Peter 1:13 (Pym 110, 14781). -/
def v0_12 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Alpha, .Nu, .Alpha, .Zeta, .Omega, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Omicron, .Sigma, .Phi, .Upsilon, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Nu, .Omicron, .Iota, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Nu, .Eta, .Phi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omega, .SigmaFinal],
    [.Epsilon, .Lambda, .Pi, .Iota, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Phi, .Epsilon, .Rho, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Psi, .Epsilon, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_12_pair : verseCount .Greek v0_12 = 110 ∧ verseTotal .Greek v0_12 = 14781 := ⟨rfl, rfl⟩

/-- 1 Peter 1:14 (Pym 68, 8053). -/
def v0_13 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Upsilon, .Pi, .Alpha, .Kappa, .Omicron, .Eta, .SigmaFinal],
    [.Mu, .Eta],
    [.Sigma, .Upsilon, .Sigma, .Chi, .Eta, .Mu, .Alpha, .Tau, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Gamma, .Nu, .Omicron, .Iota, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v0_13_pair : verseCount .Greek v0_13 = 68 ∧ verseTotal .Greek v0_13 = 8053 := ⟨rfl, rfl⟩

/-- 1 Peter 1:15 (Pym 65, 5055). -/
def v0_14 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Nu, .Tau, .Alpha],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Alpha, .Gamma, .Iota, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Rho, .Omicron, .Phi, .Eta],
    [.Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta, .Tau, .Epsilon]
  ]
theorem v0_14_pair : verseCount .Greek v0_14 = 65 ∧ verseTotal .Greek v0_14 = 5055 := ⟨rfl, rfl⟩

/-- 1 Peter 1:16 (Pym 39, 3267). -/
def v0_15 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron, .Tau, .Iota],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Gamma, .Iota, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Alpha, .Gamma, .Iota, .Omicron, .SigmaFinal]
  ]
theorem v0_15_pair : verseCount .Greek v0_15 = 39 ∧ verseTotal .Greek v0_15 = 3267 := ⟨rfl, rfl⟩

/-- 1 Peter 1:17 (Pym 108, 13247). -/
def v0_16 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Pi, .Iota, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Lambda, .Eta, .Mu, .Pi, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Nu, .Omicron, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Phi, .Omicron, .Beta, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Omicron, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Rho, .Alpha, .Phi, .Eta, .Tau, .Epsilon]
  ]
theorem v0_16_pair : verseCount .Greek v0_16 = 108 ∧ verseTotal .Greek v0_16 = 13247 := ⟨rfl, rfl⟩

/-- 1 Peter 1:18 (Pym 84, 13506). -/
def v0_17 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Delta, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Phi, .Theta, .Alpha, .Rho, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Iota, .Omega],
    [.Eta],
    [.Chi, .Rho, .Upsilon, .Sigma, .Iota, .Omega],
    [.Epsilon, .Lambda, .Upsilon, .Tau, .Rho, .Omega, .Theta, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Alpha, .Tau, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Rho, .Omicron, .Phi, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_17_pair : verseCount .Greek v0_17 = 84 ∧ verseTotal .Greek v0_17 = 13506 := ⟨rfl, rfl⟩

/-- 1 Peter 1:19 (Pym 45, 6998). -/
def v0_18 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Iota, .Mu, .Iota, .Omega],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Iota],
    [.Omega, .SigmaFinal],
    [.Alpha, .Mu, .Nu, .Omicron, .Upsilon],
    [.Alpha, .Mu, .Omega, .Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Sigma, .Pi, .Iota, .Lambda, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_18_pair : verseCount .Greek v0_18 = 45 ∧ verseTotal .Greek v0_18 = 6998 := ⟨rfl, rfl⟩

/-- 1 Peter 1:20 (Pym 72, 10885). -/
def v0_19 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Epsilon, .Gamma, .Nu, .Omega, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Theta, .Epsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omega, .Nu],
    [.Chi, .Rho, .Omicron, .Nu, .Omega, .Nu],
    [.Delta, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_19_pair : verseCount .Greek v0_19 = 72 ∧ verseTotal .Greek v0_19 = 10885 := ⟨rfl, rfl⟩

/-- 1 Peter 1:21 (Pym 105, 12861). -/
def v0_20 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Alpha, .Nu, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Omicron, .Nu, .Tau, .Alpha],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Alpha],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Nu]
  ]
theorem v0_20_pair : verseCount .Greek v0_20 = 105 ∧ verseTotal .Greek v0_20 = 12861 := ⟨rfl, rfl⟩

/-- 1 Peter 1:22 (Pym 100, 11688). -/
def v0_21 : VerseOf .Greek := [
    [.Tau, .Alpha, .SigmaFinal],
    [.Psi, .Upsilon, .Chi, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Eta, .Gamma, .Nu, .Iota, .Kappa, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Upsilon, .Pi, .Alpha, .Kappa, .Omicron, .Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Iota, .Lambda, .Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Iota, .Alpha, .Nu],
    [.Alpha, .Nu, .Upsilon, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Kappa, .Tau, .Epsilon, .Nu, .Omega, .SigmaFinal]
  ]
theorem v0_21_pair : verseCount .Greek v0_21 = 100 ∧ verseTotal .Greek v0_21 = 11688 := ⟨rfl, rfl⟩

/-- 1 Peter 1:23 (Pym 74, 7393). -/
def v0_22 : VerseOf .Greek := [
    [.Alpha, .Nu, .Alpha, .Gamma, .Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Kappa],
    [.Sigma, .Pi, .Omicron, .Rho, .Alpha, .SigmaFinal],
    [.Phi, .Theta, .Alpha, .Rho, .Tau, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Phi, .Theta, .Alpha, .Rho, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon],
    [.Zeta, .Omega, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Nu, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_22_pair : verseCount .Greek v0_22 = 74 ∧ verseTotal .Greek v0_22 = 7393 := ⟨rfl, rfl⟩

/-- 1 Peter 1:24 (Pym 83, 10396). -/
def v0_23 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Sigma, .Alpha, .Rho, .Xi],
    [.Omega, .SigmaFinal],
    [.Chi, .Omicron, .Rho, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Omicron, .SigmaFinal],
    [.Chi, .Omicron, .Rho, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Eta, .Rho, .Alpha, .Nu, .Theta, .Eta],
    [.Omicron],
    [.Chi, .Omicron, .Rho, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Nu, .Theta, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu]
  ]
theorem v0_23_pair : verseCount .Greek v0_23 = 83 ∧ verseTotal .Greek v0_23 = 10396 := ⟨rfl, rfl⟩

/-- 1 Peter 1:25 (Pym 69, 7315). -/
def v0_24 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Rho, .Eta, .Mu, .Alpha],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Rho, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Sigma, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_24_pair : verseCount .Greek v0_24 = 69 ∧ verseTotal .Greek v0_24 = 7315 := ⟨rfl, rfl⟩

/-- 1 Peter 2:1 (Pym 78, 5544). -/
def v0_25 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Theta, .Epsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Kappa, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Delta, .Omicron, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Theta, .Omicron, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Alpha, .Lambda, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_25_pair : verseCount .Greek v0_25 = 78 ∧ verseTotal .Greek v0_25 = 5544 := ⟨rfl, rfl⟩

/-- 1 Peter 2:2 (Pym 76, 8186). -/
def v0_26 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Iota, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Tau, .Alpha],
    [.Beta, .Rho, .Epsilon, .Phi, .Eta],
    [.Tau, .Omicron],
    [.Lambda, .Omicron, .Gamma, .Iota, .Kappa, .Omicron, .Nu],
    [.Alpha, .Delta, .Omicron, .Lambda, .Omicron, .Nu],
    [.Gamma, .Alpha, .Lambda, .Alpha],
    [.Epsilon, .Pi, .Iota, .Pi, .Omicron, .Theta, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Upsilon, .Xi, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .Nu]
  ]
theorem v0_26_pair : verseCount .Greek v0_26 = 76 ∧ verseTotal .Greek v0_26 = 8186 := ⟨rfl, rfl⟩

/-- 1 Peter 2:3 (Pym 28, 3571). -/
def v0_27 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Upsilon, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Chi, .Rho, .Eta, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal]
  ]
theorem v0_27_pair : verseCount .Greek v0_27 = 28 ∧ verseTotal .Greek v0_27 = 3571 := ⟨rfl, rfl⟩

/-- 1 Peter 2:4 (Pym 84, 8582). -/
def v0_28 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Lambda, .Iota, .Theta, .Omicron, .Nu],
    [.Zeta, .Omega, .Nu, .Tau, .Alpha],
    [.Upsilon, .Pi, .Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Mu, .Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron, .Delta, .Epsilon, .Delta, .Omicron, .Kappa, .Iota, .Mu, .Alpha, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Omega],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Kappa, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu, .Tau, .Iota, .Mu, .Omicron, .Nu]
  ]
theorem v0_28_pair : verseCount .Greek v0_28 = 84 ∧ verseTotal .Greek v0_28 = 8582 := ⟨rfl, rfl⟩

/-- 1 Peter 2:5 (Pym 123, 13696). -/
def v0_29 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Omega, .SigmaFinal],
    [.Lambda, .Iota, .Theta, .Omicron, .Iota],
    [.Zeta, .Omega, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Alpha, .Tau, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Alpha, .Nu, .Epsilon, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Kappa, .Alpha, .SigmaFinal],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Upsilon, .Pi, .Rho, .Omicron, .Sigma, .Delta, .Epsilon, .Kappa, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Theta, .Epsilon, .Omega],
    [.Delta, .Iota, .Alpha],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_29_pair : verseCount .Greek v0_29 = 123 ∧ verseTotal .Greek v0_29 = 13696 := ⟨rfl, rfl⟩

/-- 1 Peter 2:6 (Pym 101, 11880). -/
def v0_30 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron, .Tau, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Chi, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Tau, .Iota, .Theta, .Eta, .Mu, .Iota],
    [.Epsilon, .Nu],
    [.Sigma, .Iota, .Omega, .Nu],
    [.Lambda, .Iota, .Theta, .Omicron, .Nu],
    [.Alpha, .Kappa, .Rho, .Omicron, .Gamma, .Omega, .Nu, .Iota, .Alpha, .Iota, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Kappa, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu, .Tau, .Iota, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Theta, .Eta]
  ]
theorem v0_30_pair : verseCount .Greek v0_30 = 101 ∧ verseTotal .Greek v0_30 = 11880 := ⟨rfl, rfl⟩

/-- 1 Peter 2:7 (Pym 101, 10352). -/
def v0_31 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Eta],
    [.Tau, .Iota, .Mu, .Eta],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Delta, .Epsilon],
    [.Lambda, .Iota, .Theta, .Omicron, .SigmaFinal],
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
theorem v0_31_pair : verseCount .Greek v0_31 = 101 ∧ verseTotal .Greek v0_31 = 10352 := ⟨rfl, rfl⟩

/-- 1 Peter 2:8 (Pym 84, 8591). -/
def v0_32 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Iota, .Theta, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Omicron, .Mu, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Tau, .Rho, .Alpha],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Omicron, .Upsilon],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Omicron, .Pi, .Tau, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omega],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Alpha, .Pi, .Epsilon, .Iota, .Theta, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_32_pair : verseCount .Greek v0_32 = 84 ∧ verseTotal .Greek v0_32 = 8591 := ⟨rfl, rfl⟩

/-- 1 Peter 2:9 (Pym 138, 14927). -/
def v0_33 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Gamma, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Kappa, .Tau, .Omicron, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Omicron, .Nu],
    [.Iota, .Epsilon, .Rho, .Alpha, .Tau, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Epsilon, .Theta, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Iota, .Nu],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Rho, .Epsilon, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Alpha, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Eta, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Kappa],
    [.Sigma, .Kappa, .Omicron, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Sigma, .Tau, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Phi, .Omega, .SigmaFinal]
  ]
theorem v0_33_pair : verseCount .Greek v0_33 = 138 ∧ verseTotal .Greek v0_33 = 14927 := ⟨rfl, rfl⟩

/-- 1 Peter 2:10 (Pym 54, 4522). -/
def v0_34 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .SigmaFinal],
    [.Nu, .Upsilon, .Nu],
    [.Delta, .Epsilon],
    [.Lambda, .Alpha, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Lambda, .Epsilon, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_34_pair : verseCount .Greek v0_34 = 54 ∧ verseTotal .Greek v0_34 = 4522 := ⟨rfl, rfl⟩

/-- 1 Peter 2:11 (Pym 102, 14203). -/
def v0_35 : VerseOf .Greek := [
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omega],
    [.Omega, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Pi, .Iota, .Delta, .Eta, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Chi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota, .Kappa, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Omega, .Nu],
    [.Alpha, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Psi, .Upsilon, .Chi, .Eta, .SigmaFinal]
  ]
theorem v0_35_pair : verseCount .Greek v0_35 = 102 ∧ verseTotal .Greek v0_35 = 14203 := ⟨rfl, rfl⟩

/-- 1 Peter 2:12 (Pym 133, 18051). -/
def v0_36 : VerseOf .Greek := [
    [.Tau, .Eta, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Rho, .Omicron, .Phi, .Eta, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Eta, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Omega],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Pi, .Omicron, .Iota, .Omega, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omega, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Epsilon, .Pi, .Omicron, .Pi, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Alpha, .Sigma, .Omega, .Sigma, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Pi, .Iota, .Sigma, .Kappa, .Omicron, .Pi, .Eta, .SigmaFinal]
  ]
theorem v0_36_pair : verseCount .Greek v0_36 = 133 ∧ verseTotal .Greek v0_36 = 18051 := ⟨rfl, rfl⟩

/-- 1 Peter 2:13 (Pym 63, 7392). -/
def v0_37 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Gamma, .Eta, .Tau, .Epsilon],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Iota, .Nu, .Eta],
    [.Kappa, .Tau, .Iota, .Sigma, .Epsilon, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota],
    [.Omega, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Epsilon, .Chi, .Omicron, .Nu, .Tau, .Iota]
  ]
theorem v0_37_pair : verseCount .Greek v0_37 = 63 ∧ verseTotal .Greek v0_37 = 7392 := ⟨rfl, rfl⟩

/-- 1 Peter 2:14 (Pym 72, 6573). -/
def v0_38 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Eta, .Gamma, .Epsilon, .Mu, .Omicron, .Sigma, .Iota, .Nu],
    [.Omega, .SigmaFinal],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Mu, .Pi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Delta, .Iota, .Kappa, .Eta, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Pi, .Omicron, .Iota, .Omega, .Nu],
    [.Epsilon, .Pi, .Alpha, .Iota, .Nu, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Pi, .Omicron, .Iota, .Omega, .Nu]
  ]
theorem v0_38_pair : verseCount .Greek v0_38 = 72 ∧ verseTotal .Greek v0_38 = 6573 := ⟨rfl, rfl⟩

/-- 1 Peter 2:15 (Pym 77, 12851). -/
def v0_39 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Phi, .Iota, .Mu, .Omicron, .Upsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Phi, .Rho, .Omicron, .Nu, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Alpha, .Gamma, .Nu, .Omega, .Sigma, .Iota, .Alpha, .Nu]
  ]
theorem v0_39_pair : verseCount .Greek v0_39 = 77 ∧ verseTotal .Greek v0_39 = 12851 := ⟨rfl, rfl⟩

/-- 1 Peter 2:16 (Pym 72, 8432). -/
def v0_40 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Kappa, .Alpha, .Lambda, .Upsilon, .Mu, .Mu, .Alpha],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Iota, .Alpha, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Omega, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota]
  ]
theorem v0_40_pair : verseCount .Greek v0_40 = 72 ∧ verseTotal .Greek v0_40 = 8432 := ⟨rfl, rfl⟩

/-- 1 Peter 2:17 (Pym 65, 6144). -/
def v0_41 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Iota, .Mu, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Tau, .Eta, .Tau, .Alpha],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Phi, .Omicron, .Beta, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Alpha],
    [.Tau, .Iota, .Mu, .Alpha, .Tau, .Epsilon]
  ]
theorem v0_41_pair : verseCount .Greek v0_41 = 65 ∧ verseTotal .Greek v0_41 = 6144 := ⟨rfl, rfl⟩

/-- 1 Peter 2:18 (Pym 96, 8643). -/
def v0_42 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Omicron, .Iota, .Kappa, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Sigma, .Sigma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Phi, .Omicron, .Beta, .Omega],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon, .Sigma, .Pi, .Omicron, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Epsilon, .Iota, .Kappa, .Epsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Kappa, .Omicron, .Lambda, .Iota, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_42_pair : verseCount .Greek v0_42 = 96 ∧ verseTotal .Greek v0_42 = 8643 := ⟨rfl, rfl⟩

/-- 1 Peter 2:19 (Pym 60, 8763). -/
def v0_43 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Delta, .Eta, .Sigma, .Iota, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Omicron, .Phi, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Lambda, .Upsilon, .Pi, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Chi, .Omega, .Nu],
    [.Alpha, .Delta, .Iota, .Kappa, .Omega, .SigmaFinal]
  ]
theorem v0_43_pair : verseCount .Greek v0_43 = 60 ∧ verseTotal .Greek v0_43 = 8763 := ⟨rfl, rfl⟩

/-- 1 Peter 2:20 (Pym 111, 10615). -/
def v0_44 : VerseOf .Greek := [
    [.Pi, .Omicron, .Iota, .Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Lambda, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Alpha, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Omicron, .Lambda, .Alpha, .Phi, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Upsilon, .Pi, .Omicron, .Mu, .Epsilon, .Nu, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Iota],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron, .Mu, .Epsilon, .Nu, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v0_44_pair : verseCount .Greek v0_44 = 111 ∧ verseTotal .Greek v0_44 = 10615 := ⟨rfl, rfl⟩

/-- 1 Peter 2:21 (Pym 104, 12668). -/
def v0_45 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Kappa, .Lambda, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Theta, .Epsilon, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Upsilon, .Pi, .Omicron, .Lambda, .Iota, .Mu, .Pi, .Alpha, .Nu, .Omega, .Nu],
    [.Upsilon, .Pi, .Omicron, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Pi, .Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Eta, .Tau, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Chi, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_45_pair : verseCount .Greek v0_45 = 104 ∧ verseTotal .Greek v0_45 = 12668 := ⟨rfl, rfl⟩

/-- 1 Peter 2:22 (Pym 52, 6318). -/
def v0_46 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Theta, .Eta],
    [.Delta, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_46_pair : verseCount .Greek v0_46 = 52 ∧ verseTotal .Greek v0_46 = 6318 := ⟨rfl, rfl⟩

/-- 1 Peter 2:23 (Pym 74, 8341). -/
def v0_47 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Lambda, .Omicron, .Iota, .Delta, .Omicron, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu, .Tau, .Epsilon, .Lambda, .Omicron, .Iota, .Delta, .Omicron, .Rho, .Epsilon, .Iota],
    [.Pi, .Alpha, .Sigma, .Chi, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Pi, .Epsilon, .Iota, .Lambda, .Epsilon, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Iota, .Delta, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Tau, .Omega],
    [.Kappa, .Rho, .Iota, .Nu, .Omicron, .Nu, .Tau, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .SigmaFinal]
  ]
theorem v0_47_pair : verseCount .Greek v0_47 = 74 ∧ verseTotal .Greek v0_47 = 8341 := ⟨rfl, rfl⟩

/-- 1 Peter 2:24 (Pym 119, 15780). -/
def v0_48 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Eta, .Nu, .Epsilon, .Gamma, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Xi, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Eta],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta],
    [.Zeta, .Eta, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon],
    [.Tau, .Omega],
    [.Mu, .Omega, .Lambda, .Omega, .Pi, .Iota],
    [.Iota, .Alpha, .Theta, .Eta, .Tau, .Epsilon]
  ]
theorem v0_48_pair : verseCount .Greek v0_48 = 119 ∧ verseTotal .Greek v0_48 = 15780 := ⟨rfl, rfl⟩

/-- 1 Peter 2:25 (Pym 80, 11550). -/
def v0_49 : VerseOf .Greek := [
    [.Eta, .Tau, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Alpha],
    [.Pi, .Lambda, .Alpha, .Nu, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Tau, .Rho, .Alpha, .Phi, .Eta, .Tau, .Epsilon],
    [.Nu, .Upsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Mu, .Epsilon, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Kappa, .Omicron, .Pi, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Psi, .Upsilon, .Chi, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_49_pair : verseCount .Greek v0_49 = 80 ∧ verseTotal .Greek v0_49 = 11550 := ⟨rfl, rfl⟩

/-- 1 Peter 3:1 (Pym 123, 14367). -/
def v0_50 : VerseOf .Greek := [
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Epsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Sigma, .Sigma, .Omicron, .Mu, .Epsilon, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Delta, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha, .Sigma, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Iota, .Theta, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omega],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Rho, .Omicron, .Phi, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Upsilon],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon],
    [.Kappa, .Epsilon, .Rho, .Delta, .Eta, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_50_pair : verseCount .Greek v0_50 = 123 ∧ verseTotal .Greek v0_50 = 14367 := ⟨rfl, rfl⟩

/-- 1 Peter 3:2 (Pym 41, 6163). -/
def v0_51 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Omicron, .Pi, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Phi, .Omicron, .Beta, .Omega],
    [.Alpha, .Gamma, .Nu, .Eta, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Rho, .Omicron, .Phi, .Eta, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_51_pair : verseCount .Greek v0_51 = 41 ∧ verseTotal .Greek v0_51 = 6163 := ⟨rfl, rfl⟩

/-- 1 Peter 3:3 (Pym 72, 13625). -/
def v0_52 : VerseOf .Greek := [
    [.Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Omega],
    [.Omicron, .Upsilon, .Chi],
    [.Omicron],
    [.Epsilon, .Xi, .Omega, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Mu, .Pi, .Lambda, .Omicron, .Kappa, .Eta, .SigmaFinal],
    [.Tau, .Rho, .Iota, .Chi, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Theta, .Epsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Chi, .Rho, .Upsilon, .Sigma, .Iota, .Omega, .Nu],
    [.Eta],
    [.Epsilon, .Nu, .Delta, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Omega, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal]
  ]
theorem v0_52_pair : verseCount .Greek v0_52 = 72 ∧ verseTotal .Greek v0_52 = 13625 := ⟨rfl, rfl⟩

/-- 1 Peter 3:4 (Pym 97, 15216). -/
def v0_53 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Omicron],
    [.Kappa, .Rho, .Upsilon, .Pi, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Phi, .Theta, .Alpha, .Rho, .Tau, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Alpha, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Sigma, .Upsilon, .Chi, .Iota, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Lambda, .Upsilon, .Tau, .Epsilon, .Lambda, .Epsilon, .SigmaFinal]
  ]
theorem v0_53_pair : verseCount .Greek v0_53 = 97 ∧ verseTotal .Greek v0_53 = 15216 := ⟨rfl, rfl⟩

/-- 1 Peter 3:5 (Pym 94, 8747). -/
def v0_54 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Alpha, .Gamma, .Iota, .Alpha, .Iota],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Epsilon, .SigmaFinal],
    [.Alpha, .Iota],
    [.Epsilon, .Lambda, .Pi, .Iota, .Zeta, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Alpha, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Sigma, .Sigma, .Omicron, .Mu, .Epsilon, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Delta, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha, .Sigma, .Iota, .Nu]
  ]
theorem v0_54_pair : verseCount .Greek v0_54 = 94 ∧ verseTotal .Greek v0_54 = 8747 := ⟨rfl, rfl⟩

/-- 1 Peter 3:6 (Pym 101, 10078). -/
def v0_55 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Rho, .Alpha],
    [.Upsilon, .Pi, .Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Eta, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Alpha, .Iota],
    [.Mu, .Eta, .Delta, .Epsilon, .Mu, .Iota, .Alpha, .Nu],
    [.Pi, .Tau, .Omicron, .Eta, .Sigma, .Iota, .Nu]
  ]
theorem v0_55_pair : verseCount .Greek v0_55 = 101 ∧ verseTotal .Greek v0_55 = 10078 := ⟨rfl, rfl⟩

/-- 1 Peter 3:7 (Pym 146, 21214). -/
def v0_56 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Gamma, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Omega, .SigmaFinal],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Sigma, .Tau, .Epsilon, .Rho, .Omega],
    [.Sigma, .Kappa, .Epsilon, .Upsilon, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Epsilon, .Iota, .Omega],
    [.Alpha, .Pi, .Omicron, .Nu, .Epsilon, .Mu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Iota, .Mu, .Eta, .Nu],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Eta],
    [.Epsilon, .Gamma, .Kappa, .Omicron, .Pi, .Tau, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_56_pair : verseCount .Greek v0_56 = 146 ∧ verseTotal .Greek v0_56 = 21214 := ⟨rfl, rfl⟩

/-- 1 Peter 3:8 (Pym 67, 7720). -/
def v0_57 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Phi, .Rho, .Omicron, .Nu, .Epsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Mu, .Pi, .Alpha, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Iota, .Lambda, .Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Epsilon, .Upsilon, .Sigma, .Pi, .Lambda, .Alpha, .Gamma, .Chi, .Nu, .Omicron, .Iota],
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omicron, .Phi, .Rho, .Omicron, .Nu, .Epsilon, .SigmaFinal]
  ]
theorem v0_57_pair : verseCount .Greek v0_57 = 67 ∧ verseTotal .Greek v0_57 = 7720 := ⟨rfl, rfl⟩

/-- 1 Peter 3:9 (Pym 116, 9586). -/
def v0_58 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Alpha, .Pi, .Omicron, .Delta, .Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Nu],
    [.Alpha, .Nu, .Tau, .Iota],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Upsilon],
    [.Eta],
    [.Lambda, .Omicron, .Iota, .Delta, .Omicron, .Rho, .Iota, .Alpha, .Nu],
    [.Alpha, .Nu, .Tau, .Iota],
    [.Lambda, .Omicron, .Iota, .Delta, .Omicron, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Nu, .Alpha, .Nu, .Tau, .Iota, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Kappa, .Lambda, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Iota, .Alpha, .Nu],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Eta, .Sigma, .Eta, .Tau, .Epsilon]
  ]
theorem v0_58_pair : verseCount .Greek v0_58 = 116 ∧ verseTotal .Greek v0_58 = 9586 := ⟨rfl, rfl⟩

/-- 1 Peter 3:10 (Pym 89, 8840). -/
def v0_59 : VerseOf .Greek := [
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Theta, .Epsilon, .Lambda, .Omega, .Nu],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Theta, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Upsilon, .Sigma, .Alpha, .Tau, .Omega],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Epsilon, .Iota, .Lambda, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Iota],
    [.Delta, .Omicron, .Lambda, .Omicron, .Nu]
  ]
theorem v0_59_pair : verseCount .Greek v0_59 = 89 ∧ verseTotal .Greek v0_59 = 8840 := ⟨rfl, rfl⟩

/-- 1 Peter 3:11 (Pym 66, 8161). -/
def v0_60 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Iota, .Nu, .Alpha, .Tau, .Omega],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Tau, .Omega],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Zeta, .Eta, .Tau, .Eta, .Sigma, .Alpha, .Tau, .Omega],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Omega, .Xi, .Alpha, .Tau, .Omega],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v0_60_pair : verseCount .Greek v0_60 = 66 ∧ verseTotal .Greek v0_60 = 8161 := ⟨rfl, rfl⟩

/-- 1 Peter 3:12 (Pym 85, 11043). -/
def v0_61 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon, .Eta, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Kappa, .Alpha]
  ]
theorem v0_61_pair : verseCount .Greek v0_61 = 85 ∧ verseTotal .Greek v0_61 = 11043 := ⟨rfl, rfl⟩

/-- 1 Peter 3:13 (Pym 44, 5889). -/
def v0_62 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Alpha, .Kappa, .Omega, .Sigma, .Omega, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Upsilon],
    [.Zeta, .Eta, .Lambda, .Omega, .Tau, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Nu, .Eta, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_62_pair : verseCount .Greek v0_62 = 44 ∧ verseTotal .Greek v0_62 = 5889 := ⟨rfl, rfl⟩

/-- 1 Peter 3:14 (Pym 76, 7466). -/
def v0_63 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Chi, .Omicron, .Iota, .Tau, .Epsilon],
    [.Delta, .Iota, .Alpha],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Phi, .Omicron, .Beta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Mu, .Eta],
    [.Phi, .Omicron, .Beta, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Tau, .Alpha, .Rho, .Alpha, .Chi, .Theta, .Eta, .Tau, .Epsilon]
  ]
theorem v0_63_pair : verseCount .Greek v0_63 = 76 ∧ verseTotal .Greek v0_63 = 7466 := ⟨rfl, rfl⟩

/-- 1 Peter 3:15 (Pym 111, 11621). -/
def v0_64 : VerseOf .Greek := [
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Iota, .Alpha, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Omicron, .Iota],
    [.Alpha, .Epsilon, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omicron, .Gamma, .Iota, .Alpha, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omega],
    [.Alpha, .Iota, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Omicron, .SigmaFinal]
  ]
theorem v0_64_pair : verseCount .Greek v0_64 = 111 ∧ verseTotal .Greek v0_64 = 11621 := ⟨rfl, rfl⟩

/-- 1 Peter 3:16 (Pym 125, 15334). -/
def v0_65 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Rho, .Alpha, .Upsilon, .Tau, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Delta, .Eta, .Sigma, .Iota, .Nu],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Theta, .Eta, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Omega],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Epsilon, .Pi, .Eta, .Rho, .Epsilon, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Alpha, .Theta, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Rho, .Omicron, .Phi, .Eta, .Nu]
  ]
theorem v0_65_pair : verseCount .Greek v0_65 = 125 ∧ verseTotal .Greek v0_65 = 15334 := ⟨rfl, rfl⟩

/-- 1 Peter 3:17 (Pym 68, 6326). -/
def v0_66 : VerseOf .Greek := [
    [.Kappa, .Rho, .Epsilon, .Iota, .Tau, .Tau, .Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Theta, .Epsilon, .Lambda, .Omicron, .Iota],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Sigma, .Chi, .Epsilon, .Iota, .Nu],
    [.Eta],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v0_66_pair : verseCount .Greek v0_66 = 68 ∧ verseTotal .Greek v0_66 = 6326 := ⟨rfl, rfl⟩

/-- 1 Peter 3:18 (Pym 112, 12522). -/
def v0_67 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Alpha, .Xi],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Omega, .Nu],
    [.Epsilon, .Pi, .Alpha, .Theta, .Epsilon, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Alpha, .Delta, .Iota, .Kappa, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Alpha, .Gamma, .Alpha, .Gamma, .Eta],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omega, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Zeta, .Omega, .Omicron, .Pi, .Omicron, .Iota, .Eta, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota]
  ]
theorem v0_67_pair : verseCount .Greek v0_67 = 112 ∧ verseTotal .Greek v0_67 = 12522 := ⟨rfl, rfl⟩

/-- 1 Peter 3:19 (Pym 44, 4843). -/
def v0_68 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Sigma, .Iota, .Nu],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Eta, .Rho, .Upsilon, .Xi, .Epsilon, .Nu]
  ]
theorem v0_68_pair : verseCount .Greek v0_68 = 44 ∧ verseTotal .Greek v0_68 = 4843 := ⟨rfl, rfl⟩

/-- 1 Peter 3:20 (Pym 129, 15974). -/
def v0_69 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Iota, .Theta, .Eta, .Sigma, .Alpha, .Sigma, .Iota, .Nu],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Omicron, .Tau, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Xi, .Epsilon, .Delta, .Epsilon, .Chi, .Epsilon, .Tau, .Omicron],
    [.Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Iota, .Alpha],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Nu, .Omega, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Kappa, .Epsilon, .Upsilon, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Iota, .Beta, .Omega, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Kappa, .Tau, .Omega],
    [.Psi, .Upsilon, .Chi, .Alpha, .Iota],
    [.Delta, .Iota, .Epsilon, .Sigma, .Omega, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Iota],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_69_pair : verseCount .Greek v0_69 = 129 ∧ verseTotal .Greek v0_69 = 15974 := ⟨rfl, rfl⟩

/-- 1 Peter 3:21 (Pym 115, 14839). -/
def v0_70 : VerseOf .Greek := [
    [.Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Iota, .Tau, .Upsilon, .Pi, .Omicron, .Nu],
    [.Nu, .Upsilon, .Nu],
    [.Sigma, .Omega, .Zeta, .Epsilon, .Iota],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Mu, .Alpha],
    [.Omicron, .Upsilon],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Theta, .Epsilon, .Sigma, .Iota, .SigmaFinal],
    [.Rho, .Upsilon, .Pi, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Delta, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Theta, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Rho, .Omega, .Tau, .Eta, .Mu, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Delta, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_70_pair : verseCount .Greek v0_70 = 115 ∧ verseTotal .Greek v0_70 = 14839 := ⟨rfl, rfl⟩

/-- 1 Peter 3:22 (Pym 81, 10748). -/
def v0_71 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Delta, .Epsilon, .Xi, .Iota, .Alpha],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Gamma, .Epsilon, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Omega, .Nu]
  ]
theorem v0_71_pair : verseCount .Greek v0_71 = 81 ∧ verseTotal .Greek v0_71 = 10748 := ⟨rfl, rfl⟩

/-- 1 Peter 4:1 (Pym 85, 9206). -/
def v0_72 : VerseOf .Greek := [
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Alpha, .Theta, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Epsilon, .Nu, .Nu, .Omicron, .Iota, .Alpha, .Nu],
    [.Omicron, .Pi, .Lambda, .Iota, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Theta, .Omega, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Pi, .Epsilon, .Pi, .Alpha, .Upsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_72_pair : verseCount .Greek v0_72 = 85 ∧ verseTotal .Greek v0_72 = 9206 := ⟨rfl, rfl⟩

/-- 1 Peter 4:2 (Pym 76, 7746). -/
def v0_73 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Eta, .Kappa, .Epsilon, .Tau, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Iota],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Lambda, .Omicron, .Iota, .Pi, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Beta, .Iota, .Omega, .Sigma, .Alpha, .Iota],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Nu]
  ]
theorem v0_73_pair : verseCount .Greek v0_73 = 76 ∧ verseTotal .Greek v0_73 = 7746 := ⟨rfl, rfl⟩

/-- 1 Peter 4:3 (Pym 142, 15529). -/
def v0_74 : VerseOf .Greek := [
    [.Alpha, .Rho, .Kappa, .Epsilon, .Tau, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Omega, .SigmaFinal],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Iota, .Rho, .Gamma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Pi, .Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Sigma, .Epsilon, .Lambda, .Gamma, .Epsilon, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Nu, .Omicron, .Phi, .Lambda, .Upsilon, .Gamma, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Omega, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Theta, .Epsilon, .Mu, .Iota, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Omicron, .Lambda, .Alpha, .Tau, .Rho, .Iota, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v0_74_pair : verseCount .Greek v0_74 = 142 ∧ verseTotal .Greek v0_74 = 15529 := ⟨rfl, rfl⟩

/-- 1 Peter 4:4 (Pym 73, 12151). -/
def v0_75 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Omega],
    [.Xi, .Epsilon, .Nu, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Sigma, .Upsilon, .Nu, .Tau, .Rho, .Epsilon, .Chi, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Sigma, .Omega, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Chi, .Upsilon, .Sigma, .Iota, .Nu],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_75_pair : verseCount .Greek v0_75 = 73 ∧ verseTotal .Greek v0_75 = 12151 := ⟨rfl, rfl⟩

/-- 1 Peter 4:5 (Pym 55, 8173). -/
def v0_76 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Alpha, .Pi, .Omicron, .Delta, .Omega, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Omega, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Iota],
    [.Kappa, .Rho, .Iota, .Nu, .Alpha, .Iota],
    [.Zeta, .Omega, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_76_pair : verseCount .Greek v0_76 = 55 ∧ verseTotal .Greek v0_76 = 8173 := ⟨rfl, rfl⟩

/-- 1 Peter 4:6 (Pym 85, 8662). -/
def v0_77 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Upsilon, .Eta, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Sigma, .Theta, .Eta],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Rho, .Iota, .Theta, .Omega, .Sigma, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Zeta, .Omega, .Sigma, .Iota],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota]
  ]
theorem v0_77_pair : verseCount .Greek v0_77 = 85 ∧ verseTotal .Greek v0_77 = 8662 := ⟨rfl, rfl⟩

/-- 1 Peter 4:7 (Pym 57, 8084). -/
def v0_78 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron],
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Eta, .Gamma, .Gamma, .Iota, .Kappa, .Epsilon, .Nu],
    [.Sigma, .Omega, .Phi, .Rho, .Omicron, .Nu, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Eta, .Psi, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Alpha, .SigmaFinal]
  ]
theorem v0_78_pair : verseCount .Greek v0_78 = 57 ∧ verseTotal .Greek v0_78 = 8084 := ⟨rfl, rfl⟩

/-- 1 Peter 4:8 (Pym 71, 8259). -/
def v0_79 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu],
    [.Epsilon, .Kappa, .Tau, .Epsilon, .Nu, .Eta],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Kappa, .Alpha, .Lambda, .Upsilon, .Pi, .Tau, .Epsilon, .Iota],
    [.Pi, .Lambda, .Eta, .Theta, .Omicron, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Omega, .Nu]
  ]
theorem v0_79_pair : verseCount .Greek v0_79 = 71 ∧ verseTotal .Greek v0_79 = 8259 := ⟨rfl, rfl⟩

/-- 1 Peter 4:9 (Pym 33, 3434). -/
def v0_80 : VerseOf .Greek := [
    [.Phi, .Iota, .Lambda, .Omicron, .Xi, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Upsilon],
    [.Gamma, .Omicron, .Gamma, .Gamma, .Upsilon, .Sigma, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_80_pair : verseCount .Greek v0_80 = 33 ∧ verseTotal .Greek v0_80 = 3434 := ⟨rfl, rfl⟩

/-- 1 Peter 4:10 (Pym 86, 10147). -/
def v0_81 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Sigma, .Mu, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Iota],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu, .Omicron, .Mu, .Omicron, .Iota],
    [.Pi, .Omicron, .Iota, .Kappa, .Iota, .Lambda, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_81_pair : verseCount .Greek v0_81 = 86 ∧ verseTotal .Greek v0_81 = 10147 := ⟨rfl, rfl⟩

/-- 1 Peter 4:11 (Pym 145, 18259). -/
def v0_82 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Omega, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Iota, .Alpha],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Epsilon, .Iota],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Iota, .Sigma, .Chi, .Upsilon, .Omicron, .SigmaFinal],
    [.Eta, .SigmaFinal],
    [.Chi, .Omicron, .Rho, .Eta, .Gamma, .Epsilon, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Zeta, .Eta, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Omega],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Kappa, .Rho, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Omega, .Nu],
    [.Alpha, .Mu, .Eta, .Nu]
  ]
theorem v0_82_pair : verseCount .Greek v0_82 = 145 ∧ verseTotal .Greek v0_82 = 18259 := ⟨rfl, rfl⟩

/-- 1 Peter 4:12 (Pym 82, 8550). -/
def v0_83 : VerseOf .Greek := [
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota],
    [.Mu, .Eta],
    [.Xi, .Epsilon, .Nu, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Tau, .Eta],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Upsilon, .Rho, .Omega, .Sigma, .Epsilon, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Mu, .Omicron, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Gamma, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta],
    [.Omega, .SigmaFinal],
    [.Xi, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Sigma, .Upsilon, .Mu, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_83_pair : verseCount .Greek v0_83 = 82 ∧ verseTotal .Greek v0_83 = 8550 := ⟨rfl, rfl⟩

/-- 1 Peter 4:13 (Pym 99, 11789). -/
def v0_84 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Theta, .Omicron],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Theta, .Eta, .Mu, .Alpha, .Sigma, .Iota, .Nu],
    [.Chi, .Alpha, .Iota, .Rho, .Epsilon, .Tau, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Psi, .Epsilon, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Chi, .Alpha, .Rho, .Eta, .Tau, .Epsilon],
    [.Alpha, .Gamma, .Alpha, .Lambda, .Lambda, .Iota, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v0_84_pair : verseCount .Greek v0_84 = 99 ∧ verseTotal .Greek v0_84 = 11789 := ⟨rfl, rfl⟩

/-- 1 Peter 4:14 (Pym 84, 8744). -/
def v0_85 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Omicron, .Nu, .Epsilon, .Iota, .Delta, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Nu],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Epsilon, .Phi],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Pi, .Alpha, .Upsilon, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_85_pair : verseCount .Greek v0_85 = 84 ∧ verseTotal .Greek v0_85 = 8744 := ⟨rfl, rfl⟩

/-- 1 Peter 4:15 (Pym 64, 9647). -/
def v0_86 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Alpha, .Sigma, .Chi, .Epsilon, .Tau, .Omega],
    [.Omega, .SigmaFinal],
    [.Phi, .Omicron, .Nu, .Epsilon, .Upsilon, .SigmaFinal],
    [.Eta],
    [.Kappa, .Lambda, .Epsilon, .Pi, .Tau, .Eta, .SigmaFinal],
    [.Eta],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Pi, .Omicron, .Iota, .Omicron, .SigmaFinal],
    [.Eta],
    [.Omega, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Tau, .Rho, .Iota, .Epsilon, .Pi, .Iota, .Sigma, .Kappa, .Omicron, .Pi, .Omicron, .SigmaFinal]
  ]
theorem v0_86_pair : verseCount .Greek v0_86 = 64 ∧ verseTotal .Greek v0_86 = 9647 := ⟨rfl, rfl⟩

/-- 1 Peter 4:16 (Pym 61, 10264). -/
def v0_87 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Omega, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Iota, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Mu, .Eta],
    [.Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Epsilon, .Sigma, .Theta, .Omega],
    [.Delta, .Omicron, .Xi, .Alpha, .Zeta, .Epsilon, .Tau, .Omega],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega]
  ]
theorem v0_87_pair : verseCount .Greek v0_87 = 61 ∧ verseTotal .Greek v0_87 = 10264 := ⟨rfl, rfl⟩

/-- 1 Peter 4:17 (Pym 103, 15933). -/
def v0_88 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Xi, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Kappa, .Rho, .Iota, .Mu, .Alpha],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Alpha, .Phi],
    [.Eta, .Mu, .Omega, .Nu],
    [.Tau, .Iota],
    [.Tau, .Omicron],
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Epsilon, .Iota, .Theta, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omega]
  ]
theorem v0_88_pair : verseCount .Greek v0_88 = 103 ∧ verseTotal .Greek v0_88 = 15933 := ⟨rfl, rfl⟩

/-- 1 Peter 4:18 (Pym 55, 5590). -/
def v0_89 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Lambda, .Iota, .SigmaFinal],
    [.Sigma, .Omega, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Sigma, .Epsilon, .Beta, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Upsilon],
    [.Phi, .Alpha, .Nu, .Epsilon, .Iota, .Tau, .Alpha, .Iota]
  ]
theorem v0_89_pair : verseCount .Greek v0_89 = 55 ∧ verseTotal .Greek v0_89 = 5590 := ⟨rfl, rfl⟩

/-- 1 Peter 4:19 (Pym 87, 13218). -/
def v0_90 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Alpha, .Sigma, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Omega],
    [.Kappa, .Tau, .Iota, .Sigma, .Tau, .Eta],
    [.Pi, .Alpha, .Rho, .Alpha, .Tau, .Iota, .Theta, .Epsilon, .Sigma, .Theta, .Omega, .Sigma, .Alpha, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Psi, .Upsilon, .Chi, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Pi, .Omicron, .Iota, .Iota, .Alpha]
  ]
theorem v0_90_pair : verseCount .Greek v0_90 = 87 ∧ verseTotal .Greek v0_90 = 13218 := ⟨rfl, rfl⟩

/-- 1 Peter 5:1 (Pym 118, 16514). -/
def v0_91 : VerseOf .Greek := [
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omega],
    [.Omicron],
    [.Sigma, .Upsilon, .Mu, .Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Theta, .Eta, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Pi, .Tau, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_91_pair : verseCount .Greek v0_91 = 118 ∧ verseTotal .Greek v0_91 = 16514 := ⟨rfl, rfl⟩

/-- 1 Peter 5:2 (Pym 105, 12381). -/
def v0_92 : VerseOf .Greek := [
    [.Pi, .Omicron, .Iota, .Mu, .Alpha, .Nu, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Omicron, .Iota, .Mu, .Nu, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Sigma, .Kappa, .Omicron, .Pi, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Alpha, .Nu, .Alpha, .Gamma, .Kappa, .Alpha, .Sigma, .Tau, .Omega, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Kappa, .Omicron, .Upsilon, .Sigma, .Iota, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Alpha, .Iota, .Sigma, .Chi, .Rho, .Omicron, .Kappa, .Epsilon, .Rho, .Delta, .Omega, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Omega, .SigmaFinal]
  ]
theorem v0_92_pair : verseCount .Greek v0_92 = 105 ∧ verseTotal .Greek v0_92 = 12381 := ⟨rfl, rfl⟩

/-- 1 Peter 5:3 (Pym 58, 7822). -/
def v0_93 : VerseOf .Greek := [
    [.Mu, .Eta, .Delta],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Upsilon, .Rho, .Iota, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Lambda, .Eta, .Rho, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Upsilon, .Pi, .Omicron, .Iota],
    [.Gamma, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Mu, .Nu, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_93_pair : verseCount .Greek v0_93 = 58 ∧ verseTotal .Greek v0_93 = 7822 := ⟨rfl, rfl⟩

/-- 1 Peter 5:4 (Pym 69, 7615). -/
def v0_94 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Theta, .Epsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Chi, .Iota, .Pi, .Omicron, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Omicron, .Mu, .Iota, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Alpha, .Nu, .Tau, .Iota, .Nu, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Sigma, .Tau, .Epsilon, .Phi, .Alpha, .Nu, .Omicron, .Nu]
  ]
theorem v0_94_pair : verseCount .Greek v0_94 = 69 ∧ verseTotal .Greek v0_94 = 7615 := ⟨rfl, rfl⟩

/-- 1 Peter 5:5 (Pym 135, 15910). -/
def v0_95 : VerseOf .Greek := [
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .SigmaFinal],
    [.Nu, .Epsilon, .Omega, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Gamma, .Eta, .Tau, .Epsilon],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omicron, .Phi, .Rho, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Epsilon, .Gamma, .Kappa, .Omicron, .Mu, .Beta, .Omega, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Eta, .Phi, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Iota, .Tau, .Alpha, .Sigma, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Delta, .Omega, .Sigma, .Iota, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Nu]
  ]
theorem v0_95_pair : verseCount .Greek v0_95 = 135 ∧ verseTotal .Greek v0_95 = 15910 := ⟨rfl, rfl⟩

/-- 1 Peter 5:6 (Pym 59, 9245). -/
def v0_96 : VerseOf .Greek := [
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omega, .Theta, .Eta, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Rho, .Alpha, .Tau, .Alpha, .Iota, .Alpha, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Upsilon, .Psi, .Omega, .Sigma, .Eta],
    [.Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota, .Rho, .Omega]
  ]
theorem v0_96_pair : verseCount .Greek v0_96 = 59 ∧ verseTotal .Greek v0_96 = 9245 := ⟨rfl, rfl⟩

/-- 1 Peter 5:7 (Pym 58, 8099). -/
def v0_97 : VerseOf .Greek := [
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Mu, .Epsilon, .Rho, .Iota, .Mu, .Nu, .Alpha, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Rho, .Iota, .Psi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Mu, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_97_pair : verseCount .Greek v0_97 = 58 ∧ verseTotal .Greek v0_97 = 8099 := ⟨rfl, rfl⟩

/-- 1 Peter 5:8 (Pym 81, 10488). -/
def v0_98 : VerseOf .Greek := [
    [.Nu, .Eta, .Psi, .Alpha, .Tau, .Epsilon],
    [.Gamma, .Rho, .Eta, .Gamma, .Omicron, .Rho, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Omicron],
    [.Alpha, .Nu, .Tau, .Iota, .Delta, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Lambda, .Epsilon, .Omega, .Nu],
    [.Omega, .Rho, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota],
    [.Zeta, .Eta, .Tau, .Omega, .Nu],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha, .Pi, .Iota, .Epsilon, .Iota, .Nu]
  ]
theorem v0_98_pair : verseCount .Greek v0_98 = 81 ∧ verseTotal .Greek v0_98 = 10488 := ⟨rfl, rfl⟩

/-- 1 Peter 5:9 (Pym 87, 13389). -/
def v0_99 : VerseOf .Greek := [
    [.Omega],
    [.Alpha, .Nu, .Tau, .Iota, .Sigma, .Tau, .Eta, .Tau, .Epsilon],
    [.Sigma, .Tau, .Epsilon, .Rho, .Epsilon, .Omicron, .Iota],
    [.Tau, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Theta, .Eta, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Tau, .Eta, .Tau, .Iota],
    [.Epsilon, .Pi, .Iota, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v0_99_pair : verseCount .Greek v0_99 = 87 ∧ verseTotal .Greek v0_99 = 13389 := ⟨rfl, rfl⟩

/-- 1 Peter 5:10 (Pym 117, 14234). -/
def v0_100 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omicron, .Nu],
    [.Pi, .Alpha, .Theta, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Tau, .Iota, .Sigma, .Epsilon, .Iota],
    [.Sigma, .Tau, .Eta, .Rho, .Iota, .Xi, .Epsilon, .Iota],
    [.Sigma, .Theta, .Epsilon, .Nu, .Omega, .Sigma, .Epsilon, .Iota],
    [.Theta, .Epsilon, .Mu, .Epsilon, .Lambda, .Iota, .Omega, .Sigma, .Epsilon, .Iota]
  ]
theorem v0_100_pair : verseCount .Greek v0_100 = 117 ∧ verseTotal .Greek v0_100 = 14234 := ⟨rfl, rfl⟩

/-- 1 Peter 5:11 (Pym 38, 7769). -/
def v0_101 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Omicron],
    [.Kappa, .Rho, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Omega, .Nu],
    [.Alpha, .Mu, .Eta, .Nu]
  ]
theorem v0_101_pair : verseCount .Greek v0_101 = 38 ∧ verseTotal .Greek v0_101 = 7769 := ⟨rfl, rfl⟩

/-- 1 Peter 5:12 (Pym 118, 14906). -/
def v0_102 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Sigma, .Iota, .Lambda, .Omicron, .Upsilon, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Omicron, .Mu, .Alpha, .Iota],
    [.Delta, .Iota],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omega, .Nu],
    [.Epsilon, .Gamma, .Rho, .Alpha, .Psi, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omega, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Alpha, .Lambda, .Eta, .Theta, .Eta],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Sigma, .Tau, .Eta, .Tau, .Epsilon]
  ]
theorem v0_102_pair : verseCount .Greek v0_102 = 118 ∧ verseTotal .Greek v0_102 = 14906 := ⟨rfl, rfl⟩

/-- 1 Peter 5:13 (Pym 51, 5364). -/
def v0_103 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Eta],
    [.Epsilon, .Nu],
    [.Beta, .Alpha, .Beta, .Upsilon, .Lambda, .Omega, .Nu, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Kappa, .Lambda, .Epsilon, .Kappa, .Tau, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_103_pair : verseCount .Greek v0_103 = 51 ∧ verseTotal .Greek v0_103 = 5364 := ⟨rfl, rfl⟩

/-- 1 Peter 5:14 (Pym 60, 6380). -/
def v0_104 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Phi, .Iota, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega]
  ]
theorem v0_104_pair : verseCount .Greek v0_104 = 60 ∧ verseTotal .Greek v0_104 = 6380 := ⟨rfl, rfl⟩
