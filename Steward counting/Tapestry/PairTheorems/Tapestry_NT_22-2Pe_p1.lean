/-!
# The Tapestry — NT 22-2Pe, part 1 of 1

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


/-- 2 Peter 1:1 (Pym 117, 16950). -/
def v0_0 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Mu, .Epsilon, .Omega, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Sigma, .Omicron, .Tau, .Iota, .Mu, .Omicron, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Lambda, .Alpha, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Omicron, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_0_pair : verseCount .Greek v0_0 = 117 ∧ verseTotal .Greek v0_0 = 16950 := ⟨rfl, rfl⟩

/-- 2 Peter 1:2 (Pym 67, 8091). -/
def v0_1 : VerseOf .Greek := [
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Pi, .Lambda, .Eta, .Theta, .Upsilon, .Nu, .Theta, .Epsilon, .Iota, .Eta],
    [.Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_1_pair : verseCount .Greek v0_1 = 67 ∧ verseTotal .Greek v0_1 = 8091 := ⟨rfl, rfl⟩

/-- 2 Peter 1:3 (Pym 114, 13677). -/
def v0_2 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Eta, .Mu, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Sigma, .Epsilon, .Beta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Delta, .Epsilon, .Delta, .Omega, .Rho, .Eta, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Iota, .Delta, .Iota, .Alpha],
    [.Delta, .Omicron, .Xi, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Epsilon, .Tau, .Eta]
  ]
theorem v0_2_pair : verseCount .Greek v0_2 = 114 ∧ verseTotal .Greek v0_2 = 13677 := ⟨rfl, rfl⟩

/-- 2 Peter 1:4 (Pym 122, 15573). -/
def v0_3 : VerseOf .Greek := [
    [.Delta, .Iota],
    [.Omega, .Nu],
    [.Tau, .Alpha],
    [.Tau, .Iota, .Mu, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Gamma, .Iota, .Sigma, .Tau, .Alpha],
    [.Eta, .Mu, .Iota, .Nu],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Mu, .Alpha, .Tau, .Alpha],
    [.Delta, .Epsilon, .Delta, .Omega, .Rho, .Eta, .Tau, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Gamma, .Epsilon, .Nu, .Eta, .Sigma, .Theta, .Epsilon],
    [.Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Omicron, .Iota],
    [.Phi, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Phi, .Upsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega],
    [.Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha],
    [.Phi, .Theta, .Omicron, .Rho, .Alpha, .SigmaFinal]
  ]
theorem v0_3_pair : verseCount .Greek v0_3 = 122 ∧ verseTotal .Greek v0_3 = 15573 := ⟨rfl, rfl⟩

/-- 2 Peter 1:5 (Pym 98, 10857). -/
def v0_4 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Sigma, .Pi, .Omicron, .Upsilon, .Delta, .Eta, .Nu],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Iota, .Sigma, .Epsilon, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Chi, .Omicron, .Rho, .Eta, .Gamma, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Rho, .Epsilon, .Tau, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Eta],
    [.Alpha, .Rho, .Epsilon, .Tau, .Eta],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Nu, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_4_pair : verseCount .Greek v0_4 = 98 ∧ verseTotal .Greek v0_4 = 10857 := ⟨rfl, rfl⟩

/-- 2 Peter 1:6 (Pym 76, 6362). -/
def v0_5 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Eta],
    [.Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Iota],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Gamma, .Kappa, .Rho, .Alpha, .Tau, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Eta],
    [.Epsilon, .Gamma, .Kappa, .Rho, .Alpha, .Tau, .Epsilon, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Eta],
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Upsilon, .Sigma, .Epsilon, .Beta, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v0_5_pair : verseCount .Greek v0_5 = 76 ∧ verseTotal .Greek v0_5 = 6362 := ⟨rfl, rfl⟩

/-- 2 Peter 1:7 (Pym 53, 4463). -/
def v0_6 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Eta],
    [.Epsilon, .Upsilon, .Sigma, .Epsilon, .Beta, .Epsilon, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Phi, .Iota, .Lambda, .Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Iota, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Eta],
    [.Phi, .Iota, .Lambda, .Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu]
  ]
theorem v0_6_pair : verseCount .Greek v0_6 = 53 ∧ verseTotal .Greek v0_6 = 4463 := ⟨rfl, rfl⟩

/-- 2 Peter 1:8 (Pym 106, 14143). -/
def v0_7 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Lambda, .Epsilon, .Omicron, .Nu, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Alpha],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Rho, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Alpha, .Kappa, .Alpha, .Rho, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Tau, .Eta, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_7_pair : verseCount .Greek v0_7 = 106 ∧ verseTotal .Greek v0_7 = 14143 := ⟨rfl, rfl⟩

/-- 2 Peter 1:9 (Pym 85, 13636). -/
def v0_8 : VerseOf .Greek := [
    [.Omega],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Eta],
    [.Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Upsilon, .Omega, .Pi, .Alpha, .Zeta, .Omega, .Nu],
    [.Lambda, .Eta, .Theta, .Eta, .Nu],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Lambda, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Eta, .Mu, .Alpha, .Tau, .Omega, .Nu]
  ]
theorem v0_8_pair : verseCount .Greek v0_8 = 85 ∧ verseTotal .Greek v0_8 = 13636 := ⟨rfl, rfl⟩

/-- 2 Peter 1:10 (Pym 98, 9003). -/
def v0_9 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Sigma, .Pi, .Omicron, .Upsilon, .Delta, .Alpha, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Beta, .Epsilon, .Beta, .Alpha, .Iota, .Alpha, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Lambda, .Eta, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Lambda, .Omicron, .Gamma, .Eta, .Nu],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Pi, .Tau, .Alpha, .Iota, .Sigma, .Eta, .Tau, .Epsilon],
    [.Pi, .Omicron, .Tau, .Epsilon]
  ]
theorem v0_9_pair : verseCount .Greek v0_9 = 98 ∧ verseTotal .Greek v0_9 = 9003 := ⟨rfl, rfl⟩

/-- 2 Peter 1:11 (Pym 101, 14766). -/
def v0_10 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Chi, .Omicron, .Rho, .Eta, .Gamma, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Eta],
    [.Epsilon, .Iota, .Sigma, .Omicron, .Delta, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Omicron, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_10_pair : verseCount .Greek v0_10 = 101 ∧ verseTotal .Greek v0_10 = 14766 := ⟨rfl, rfl⟩

/-- 2 Peter 1:12 (Pym 87, 8466). -/
def v0_11 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Eta, .Sigma, .Omega],
    [.Alpha, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron, .Mu, .Iota, .Mu, .Nu, .Eta, .Sigma, .Kappa, .Epsilon, .Iota, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota, .Pi, .Epsilon, .Rho],
    [.Epsilon, .Iota, .Delta, .Omicron, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Eta, .Rho, .Iota, .Gamma, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Alpha, .Rho, .Omicron, .Upsilon, .Sigma, .Eta],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha]
  ]
theorem v0_11_pair : verseCount .Greek v0_11 = 87 ∧ verseTotal .Greek v0_11 = 8466 := ⟨rfl, rfl⟩

/-- 2 Peter 1:13 (Pym 69, 7881). -/
def v0_12 : VerseOf .Greek := [
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Eta, .Gamma, .Omicron, .Upsilon, .Mu, .Alpha, .Iota],
    [.Epsilon, .Phi],
    [.Omicron, .Sigma, .Omicron, .Nu],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Tau, .Omega],
    [.Sigma, .Kappa, .Eta, .Nu, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Delta, .Iota, .Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Upsilon, .Pi, .Omicron, .Mu, .Nu, .Eta, .Sigma, .Epsilon, .Iota]
  ]
theorem v0_12_pair : verseCount .Greek v0_12 = 69 ∧ verseTotal .Greek v0_12 = 7881 := ⟨rfl, rfl⟩

/-- 2 Peter 1:14 (Pym 87, 12904). -/
def v0_13 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Delta, .Omega, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Alpha, .Chi, .Iota, .Nu, .Eta],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Alpha, .Pi, .Omicron, .Theta, .Epsilon, .Sigma, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Kappa, .Eta, .Nu, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Delta, .Eta, .Lambda, .Omega, .Sigma, .Epsilon, .Nu],
    [.Mu, .Omicron, .Iota]
  ]
theorem v0_13_pair : verseCount .Greek v0_13 = 87 ∧ verseTotal .Greek v0_13 = 12904 := ⟨rfl, rfl⟩

/-- 2 Peter 1:15 (Pym 71, 7942). -/
def v0_14 : VerseOf .Greek := [
    [.Sigma, .Pi, .Omicron, .Upsilon, .Delta, .Alpha, .Sigma, .Omega],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Mu, .Eta, .Nu],
    [.Epsilon, .Xi, .Omicron, .Delta, .Omicron, .Nu],
    [.Tau, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Mu, .Nu, .Eta, .Mu, .Eta, .Nu],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v0_14_pair : verseCount .Greek v0_14 = 71 ∧ verseTotal .Greek v0_14 = 7942 := ⟨rfl, rfl⟩

/-- 2 Peter 1:16 (Pym 145, 16300). -/
def v0_15 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Sigma, .Epsilon, .Sigma, .Omicron, .Phi, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Upsilon, .Theta, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Xi, .Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Gamma, .Nu, .Omega, .Rho, .Iota, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Pi, .Omicron, .Pi, .Tau, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Nu, .Eta, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Epsilon, .Iota, .Omicron, .Tau, .Eta, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_15_pair : verseCount .Greek v0_15 = 145 ∧ verseTotal .Greek v0_15 = 16300 := ⟨rfl, rfl⟩

/-- 2 Peter 1:17 (Pym 131, 16212). -/
def v0_16 : VerseOf .Greek := [
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .Mu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Phi, .Omega, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Nu, .Epsilon, .Chi, .Theta, .Epsilon, .Iota, .Sigma, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Omicron, .Iota, .Alpha, .Sigma, .Delta, .Epsilon],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Omicron, .Pi, .Rho, .Epsilon, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Eta, .Sigma, .Alpha]
  ]
theorem v0_16_pair : verseCount .Greek v0_16 = 131 ∧ verseTotal .Greek v0_16 = 16212 := ⟨rfl, rfl⟩

/-- 2 Peter 1:18 (Pym 74, 10934). -/
def v0_17 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Xi],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Epsilon, .Chi, .Theta, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Gamma, .Iota, .Omega],
    [.Omicron, .Rho, .Epsilon, .Iota]
  ]
theorem v0_17_pair : verseCount .Greek v0_17 = 74 ∧ verseTotal .Greek v0_17 = 10934 := ⟨rfl, rfl⟩

/-- 2 Peter 1:19 (Pym 145, 21737). -/
def v0_18 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Beta, .Epsilon, .Beta, .Alpha, .Iota, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Iota, .Kappa, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Omega],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Lambda, .Upsilon, .Chi, .Nu, .Omega],
    [.Phi, .Alpha, .Iota, .Nu, .Omicron, .Nu, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Chi, .Mu, .Eta, .Rho, .Omega],
    [.Tau, .Omicron, .Pi, .Omega],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Delta, .Iota, .Alpha, .Upsilon, .Gamma, .Alpha, .Sigma, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omega, .Sigma, .Phi, .Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Tau, .Epsilon, .Iota, .Lambda, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_18_pair : verseCount .Greek v0_18 = 145 ∧ verseTotal .Greek v0_18 = 21737 := ⟨rfl, rfl⟩

/-- 2 Peter 1:20 (Pym 67, 9600). -/
def v0_19 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Iota, .Alpha],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta, .SigmaFinal],
    [.Iota, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Lambda, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Gamma, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_19_pair : verseCount .Greek v0_19 = 67 ∧ verseTotal .Greek v0_19 = 9600 := ⟨rfl, rfl⟩

/-- 2 Peter 1:21 (Pym 93, 9868). -/
def v0_20 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Eta, .Nu, .Epsilon, .Chi, .Theta, .Eta],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Iota, .Alpha],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Upsilon, .Pi, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Phi, .Epsilon, .Rho, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota]
  ]
theorem v0_20_pair : verseCount .Greek v0_20 = 93 ∧ verseTotal .Greek v0_20 = 9868 := ⟨rfl, rfl⟩

/-- 2 Peter 2:1 (Pym 173, 19826). -/
def v0_21 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Nu, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Lambda, .Alpha, .Omega],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .Iota],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Iota, .Sigma, .Alpha, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Iota, .Rho, .Epsilon, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omega, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha, .Sigma, .Alpha, .Nu, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon, .Sigma, .Pi, .Omicron, .Tau, .Eta, .Nu],
    [.Alpha, .Rho, .Nu, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Chi, .Iota, .Nu, .Eta, .Nu],
    [.Alpha, .Pi, .Omega, .Lambda, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v0_21_pair : verseCount .Greek v0_21 = 173 ∧ verseTotal .Greek v0_21 = 19826 := ⟨rfl, rfl⟩

/-- 2 Peter 2:2 (Pym 80, 7581). -/
def v0_22 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Xi, .Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Sigma, .Epsilon, .Lambda, .Gamma, .Epsilon, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Delta, .Iota],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Eta],
    [.Omicron, .Delta, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_22_pair : verseCount .Greek v0_22 = 80 ∧ verseTotal .Greek v0_22 = 7581 := ⟨rfl, rfl⟩

/-- 2 Peter 2:3 (Pym 96, 9180). -/
def v0_23 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Lambda, .Epsilon, .Omicron, .Nu, .Epsilon, .Xi, .Iota, .Alpha],
    [.Pi, .Lambda, .Alpha, .Sigma, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Mu, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Kappa, .Rho, .Iota, .Mu, .Alpha],
    [.Epsilon, .Kappa, .Pi, .Alpha, .Lambda, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Rho, .Gamma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Alpha, .Pi, .Omega, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon],
    [.Nu, .Upsilon, .Sigma, .Tau, .Alpha, .Zeta, .Epsilon, .Iota]
  ]
theorem v0_23_pair : verseCount .Greek v0_23 = 96 ∧ verseTotal .Greek v0_23 = 9180 := ⟨rfl, rfl⟩

/-- 2 Peter 2:4 (Pym 95, 11748). -/
def v0_24 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Phi, .Epsilon, .Iota, .Sigma, .Alpha, .Tau, .Omicron],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Sigma, .Epsilon, .Iota, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Zeta, .Omicron, .Phi, .Omicron, .Upsilon],
    [.Tau, .Alpha, .Rho, .Tau, .Alpha, .Rho, .Omega, .Sigma, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_24_pair : verseCount .Greek v0_24 = 95 ∧ verseTotal .Greek v0_24 = 11748 := ⟨rfl, rfl⟩

/-- 2 Peter 2:5 (Pym 93, 11018). -/
def v0_25 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Chi, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Phi, .Epsilon, .Iota, .Sigma, .Alpha, .Tau, .Omicron],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Omicron, .Gamma, .Delta, .Omicron, .Omicron, .Nu],
    [.Nu, .Omega, .Epsilon],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Eta, .Rho, .Upsilon, .Kappa, .Alpha],
    [.Epsilon, .Phi, .Upsilon, .Lambda, .Alpha, .Xi, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Lambda, .Upsilon, .Sigma, .Mu, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega],
    [.Alpha, .Sigma, .Epsilon, .Beta, .Omega, .Nu],
    [.Epsilon, .Pi, .Alpha, .Xi, .Alpha, .SigmaFinal]
  ]
theorem v0_25_pair : verseCount .Greek v0_25 = 93 ∧ verseTotal .Greek v0_25 = 11018 := ⟨rfl, rfl⟩

/-- 2 Peter 2:6 (Pym 89, 10252). -/
def v0_26 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Omicron, .Delta, .Omicron, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Omicron, .Mu, .Omicron, .Rho, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Epsilon, .Phi, .Rho, .Omega, .Sigma, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Tau, .Rho, .Omicron, .Phi, .Eta],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Kappa, .Rho, .Iota, .Nu, .Epsilon, .Nu],
    [.Upsilon, .Pi, .Omicron, .Delta, .Epsilon, .Iota, .Gamma, .Mu, .Alpha],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Sigma, .Epsilon, .Beta, .Epsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Epsilon, .Theta, .Epsilon, .Iota, .Kappa, .Omega, .SigmaFinal]
  ]
theorem v0_26_pair : verseCount .Greek v0_26 = 89 ∧ verseTotal .Greek v0_26 = 10252 := ⟨rfl, rfl⟩

/-- 2 Peter 2:7 (Pym 71, 8762). -/
def v0_27 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Nu],
    [.Lambda, .Omega, .Tau],
    [.Kappa, .Alpha, .Tau, .Alpha, .Pi, .Omicron, .Nu, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Theta, .Epsilon, .Sigma, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Sigma, .Epsilon, .Lambda, .Gamma, .Epsilon, .Iota, .Alpha],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Rho, .Omicron, .Phi, .Eta, .SigmaFinal],
    [.Epsilon, .Rho, .Rho, .Upsilon, .Sigma, .Alpha, .Tau, .Omicron]
  ]
theorem v0_27_pair : verseCount .Greek v0_27 = 71 ∧ verseTotal .Greek v0_27 = 8762 := ⟨rfl, rfl⟩

/-- 2 Peter 2:8 (Pym 93, 6999). -/
def v0_28 : VerseOf .Greek := [
    [.Beta, .Lambda, .Epsilon, .Mu, .Mu, .Alpha, .Tau, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Eta],
    [.Omicron],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Epsilon, .Xi],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Alpha, .Nu],
    [.Alpha, .Nu, .Omicron, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Beta, .Alpha, .Sigma, .Alpha, .Nu, .Iota, .Zeta, .Epsilon, .Nu]
  ]
theorem v0_28_pair : verseCount .Greek v0_28 = 93 ∧ verseTotal .Greek v0_28 = 6999 := ⟨rfl, rfl⟩

/-- 2 Peter 2:9 (Pym 80, 7326). -/
def v0_29 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Upsilon, .Sigma, .Epsilon, .Beta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Rho, .Upsilon, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Delta, .Iota, .Kappa, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Omicron, .Lambda, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .Rho, .Epsilon, .Iota, .Nu]
  ]
theorem v0_29_pair : verseCount .Greek v0_29 = 80 ∧ verseTotal .Greek v0_29 = 7326 := ⟨rfl, rfl⟩

/-- 2 Peter 2:10 (Pym 125, 14920). -/
def v0_30 : VerseOf .Greek := [
    [.Mu, .Alpha, .Lambda, .Iota, .Sigma, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha],
    [.Mu, .Iota, .Alpha, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Tau, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Phi, .Rho, .Omicron, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Lambda, .Mu, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Theta, .Alpha, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Tau, .Rho, .Epsilon, .Mu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_30_pair : verseCount .Greek v0_30 = 125 ∧ verseTotal .Greek v0_30 = 14920 := ⟨rfl, rfl⟩

/-- 2 Peter 2:11 (Pym 72, 8483). -/
def v0_31 : VerseOf .Greek := [
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota],
    [.Iota, .Sigma, .Chi, .Upsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omicron, .Nu, .Epsilon, .SigmaFinal],
    [.Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Phi, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Omicron, .Nu],
    [.Kappa, .Rho, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v0_31_pair : verseCount .Greek v0_31 = 72 ∧ verseTotal .Greek v0_31 = 8483 := ⟨rfl, rfl⟩

/-- 2 Peter 2:12 (Pym 107, 13059). -/
def v0_32 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Omega, .SigmaFinal],
    [.Alpha, .Lambda, .Omicron, .Gamma, .Alpha],
    [.Zeta, .Omega, .Alpha],
    [.Gamma, .Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Mu, .Epsilon, .Nu, .Alpha],
    [.Phi, .Upsilon, .Sigma, .Iota, .Kappa, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Theta, .Omicron, .Rho, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Nu, .Omicron, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Phi, .Theta, .Omicron, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Theta, .Alpha, .Rho, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_32_pair : verseCount .Greek v0_32 = 107 ∧ verseTotal .Greek v0_32 = 13059 := ⟨rfl, rfl⟩

/-- 2 Peter 2:13 (Pym 116, 14487). -/
def v0_33 : VerseOf .Greek := [
    [.Alpha, .Delta, .Iota, .Kappa, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Mu, .Iota, .Sigma, .Theta, .Omicron, .Nu],
    [.Alpha, .Delta, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Eta, .Delta, .Omicron, .Nu, .Eta, .Nu],
    [.Eta, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Tau, .Rho, .Upsilon, .Phi, .Eta, .Nu],
    [.Sigma, .Pi, .Iota, .Lambda, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Omega, .Mu, .Omicron, .Iota],
    [.Epsilon, .Nu, .Tau, .Rho, .Upsilon, .Phi, .Omega, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Alpha, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Upsilon, .Omega, .Chi, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_33_pair : verseCount .Greek v0_33 = 116 ∧ verseTotal .Greek v0_33 = 14487 := ⟨rfl, rfl⟩

/-- 2 Peter 2:14 (Pym 133, 15426). -/
def v0_34 : VerseOf .Greek := [
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Sigma, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Omicron, .Iota, .Chi, .Alpha, .Lambda, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Alpha, .Tau, .Alpha, .Pi, .Alpha, .Upsilon, .Sigma, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon, .Lambda, .Epsilon, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Psi, .Upsilon, .Chi, .Alpha, .SigmaFinal],
    [.Alpha, .Sigma, .Tau, .Eta, .Rho, .Iota, .Kappa, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Upsilon, .Mu, .Nu, .Alpha, .Sigma, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Pi, .Lambda, .Epsilon, .Omicron, .Nu, .Epsilon, .Xi, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha]
  ]
theorem v0_34_pair : verseCount .Greek v0_34 = 133 ∧ verseTotal .Greek v0_34 = 15426 := ⟨rfl, rfl⟩

/-- 2 Peter 2:15 (Pym 95, 8101). -/
def v0_35 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Iota, .Pi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Epsilon, .Pi, .Lambda, .Alpha, .Nu, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Xi, .Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta],
    [.Omicron, .Delta, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Lambda, .Alpha, .Alpha, .Mu],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Omicron, .Sigma, .Omicron, .Rho],
    [.Omicron, .SigmaFinal],
    [.Mu, .Iota, .Sigma, .Theta, .Omicron, .Nu],
    [.Alpha, .Delta, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Epsilon, .Nu]
  ]
theorem v0_35_pair : verseCount .Greek v0_35 = 95 ∧ verseTotal .Greek v0_35 = 8101 := ⟨rfl, rfl⟩

/-- 2 Peter 2:16 (Pym 102, 13216). -/
def v0_36 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Xi, .Iota, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Chi, .Epsilon, .Nu],
    [.Iota, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Nu, .Omicron, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron, .Zeta, .Upsilon, .Gamma, .Iota, .Omicron, .Nu],
    [.Alpha, .Phi, .Omega, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Phi, .Omega, .Nu, .Eta],
    [.Phi, .Theta, .Epsilon, .Gamma, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Omega, .Lambda, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Phi, .Rho, .Omicron, .Nu, .Iota, .Alpha, .Nu]
  ]
theorem v0_36_pair : verseCount .Greek v0_36 = 102 ∧ verseTotal .Greek v0_36 = 13216 := ⟨rfl, rfl⟩

/-- 2 Peter 2:17 (Pym 82, 8547). -/
def v0_37 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Pi, .Eta, .Gamma, .Alpha, .Iota],
    [.Alpha, .Nu, .Upsilon, .Delta, .Rho, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Mu, .Iota, .Chi, .Lambda, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Lambda, .Alpha, .Iota, .Lambda, .Alpha, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Upsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Alpha, .Iota],
    [.Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Zeta, .Omicron, .Phi, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Kappa, .Omicron, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Epsilon, .Tau, .Eta, .Rho, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v0_37_pair : verseCount .Greek v0_37 = 82 ∧ verseTotal .Greek v0_37 = 8547 := ⟨rfl, rfl⟩

/-- 2 Peter 2:18 (Pym 120, 12455). -/
def v0_38 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Epsilon, .Rho, .Omicron, .Gamma, .Kappa, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Alpha, .Tau, .Alpha, .Iota, .Omicron, .Tau, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Phi, .Theta, .Epsilon, .Gamma, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Delta, .Epsilon, .Lambda, .Epsilon, .Alpha, .Zeta, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Alpha, .Sigma, .Epsilon, .Lambda, .Gamma, .Epsilon, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omega, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Phi, .Epsilon, .Upsilon, .Gamma, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Lambda, .Alpha, .Nu, .Eta],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Rho, .Epsilon, .Phi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_38_pair : verseCount .Greek v0_38 = 120 ∧ verseTotal .Greek v0_38 = 12455 := ⟨rfl, rfl⟩

/-- 2 Peter 2:19 (Pym 92, 12423). -/
def v0_39 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Phi, .Theta, .Omicron, .Rho, .Alpha, .SigmaFinal],
    [.Omega],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Iota, .SigmaFinal],
    [.Eta, .Tau, .Tau, .Eta, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Delta, .Omicron, .Upsilon, .Lambda, .Omega, .Tau, .Alpha, .Iota]
  ]
theorem v0_39_pair : verseCount .Greek v0_39 = 92 ∧ verseTotal .Greek v0_39 = 12423 := ⟨rfl, rfl⟩

/-- 2 Peter 2:20 (Pym 147, 22053). -/
def v0_40 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Pi, .Omicron, .Phi, .Upsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha],
    [.Mu, .Iota, .Alpha, .Sigma, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Omicron, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Mu, .Pi, .Lambda, .Alpha, .Kappa, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Eta, .Tau, .Tau, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Alpha],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .Nu, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omega, .Nu]
  ]
theorem v0_40_pair : verseCount .Greek v0_40 = 147 ∧ verseTotal .Greek v0_40 = 22053 := ⟨rfl, rfl⟩

/-- 2 Peter 2:21 (Pym 109, 10940). -/
def v0_41 : VerseOf .Greek := [
    [.Kappa, .Rho, .Epsilon, .Iota, .Tau, .Tau, .Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Eta],
    [.Epsilon, .Pi, .Epsilon, .Gamma, .Nu, .Omega, .Kappa, .Epsilon, .Nu, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Eta],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Upsilon, .Pi, .Omicron, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Theta, .Epsilon, .Iota, .Sigma, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta, .SigmaFinal]
  ]
theorem v0_41_pair : verseCount .Greek v0_41 = 109 ∧ verseTotal .Greek v0_41 = 10940 := ⟨rfl, rfl⟩

/-- 2 Peter 2:22 (Pym 101, 10797). -/
def v0_42 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Mu, .Beta, .Epsilon, .Beta, .Eta, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Omicron, .Iota, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Upsilon, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Rho, .Alpha, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .SigmaFinal],
    [.Lambda, .Omicron, .Upsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Upsilon, .Lambda, .Iota, .Sigma, .Mu, .Omicron, .Nu],
    [.Beta, .Omicron, .Rho, .Beta, .Omicron, .Rho, .Omicron, .Upsilon]
  ]
theorem v0_42_pair : verseCount .Greek v0_42 = 101 ∧ verseTotal .Greek v0_42 = 10797 := ⟨rfl, rfl⟩

/-- 2 Peter 3:1 (Pym 91, 9282). -/
def v0_43 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Eta, .Delta, .Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Alpha, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Gamma, .Rho, .Alpha, .Phi, .Omega],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Lambda, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Omega],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Upsilon, .Pi, .Omicron, .Mu, .Nu, .Eta, .Sigma, .Epsilon, .Iota],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Iota, .Lambda, .Iota, .Kappa, .Rho, .Iota, .Nu, .Eta],
    [.Delta, .Iota, .Alpha, .Nu, .Omicron, .Iota, .Alpha, .Nu]
  ]
theorem v0_43_pair : verseCount .Greek v0_43 = 91 ∧ verseTotal .Greek v0_43 = 9282 := ⟨rfl, rfl⟩

/-- 2 Peter 3:2 (Pym 98, 17337). -/
def v0_44 : VerseOf .Greek := [
    [.Mu, .Nu, .Eta, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Epsilon, .Iota, .Rho, .Eta, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v0_44_pair : verseCount .Greek v0_44 = 98 ∧ verseTotal .Greek v0_44 = 17337 := ⟨rfl, rfl⟩

/-- 2 Peter 3:3 (Pym 111, 14976). -/
def v0_45 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Pi],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Pi, .Alpha, .Iota, .Gamma, .Mu, .Omicron, .Nu, .Eta],
    [.Epsilon, .Mu, .Pi, .Alpha, .Iota, .Kappa, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha, .SigmaFinal],
    [.Iota, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v0_45_pair : verseCount .Greek v0_45 = 111 ∧ verseTotal .Greek v0_45 = 14976 := ⟨rfl, rfl⟩

/-- 2 Peter 3:4 (Pym 105, 11553). -/
def v0_46 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Phi],
    [.Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Omicron, .Iota, .Mu, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Mu, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Alpha, .Pi],
    [.Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Kappa, .Tau, .Iota, .Sigma, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_46_pair : verseCount .Greek v0_46 = 105 ∧ verseTotal .Greek v0_46 = 11553 := ⟨rfl, rfl⟩

/-- 2 Peter 3:5 (Pym 97, 12438). -/
def v0_47 : VerseOf .Greek := [
    [.Lambda, .Alpha, .Nu, .Theta, .Alpha, .Nu, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Kappa, .Pi, .Alpha, .Lambda, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Eta],
    [.Epsilon, .Xi],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Sigma, .Tau, .Omega, .Sigma, .Alpha],
    [.Tau, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Lambda, .Omicron, .Gamma, .Omega]
  ]
theorem v0_47_pair : verseCount .Greek v0_47 = 97 ∧ verseTotal .Greek v0_47 = 12438 := ⟨rfl, rfl⟩

/-- 2 Peter 3:6 (Pym 39, 5406). -/
def v0_48 : VerseOf .Greek := [
    [.Delta, .Iota],
    [.Omega, .Nu],
    [.Omicron],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Upsilon, .Delta, .Alpha, .Tau, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Lambda, .Upsilon, .Sigma, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omega, .Lambda, .Epsilon, .Tau, .Omicron]
  ]
theorem v0_48_pair : verseCount .Greek v0_48 = 39 ∧ verseTotal .Greek v0_48 = 5406 := ⟨rfl, rfl⟩

/-- 2 Peter 3:7 (Pym 108, 15180). -/
def v0_49 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Nu, .Upsilon, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Gamma, .Eta],
    [.Tau, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Tau, .Epsilon, .Theta, .Eta, .Sigma, .Alpha, .Upsilon, .Rho, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Pi, .Upsilon, .Rho, .Iota],
    [.Tau, .Eta, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omega, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Sigma, .Epsilon, .Beta, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu]
  ]
theorem v0_49_pair : verseCount .Greek v0_49 = 108 ∧ verseTotal .Greek v0_49 = 15180 := ⟨rfl, rfl⟩

/-- 2 Peter 3:8 (Pym 83, 9873). -/
def v0_50 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Mu, .Eta],
    [.Lambda, .Alpha, .Nu, .Theta, .Alpha, .Nu, .Epsilon, .Tau, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Iota, .Alpha],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Omega, .SigmaFinal],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha],
    [.Epsilon, .Tau, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha],
    [.Epsilon, .Tau, .Eta],
    [.Omega, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Mu, .Iota, .Alpha]
  ]
theorem v0_50_pair : verseCount .Greek v0_50 = 83 ∧ verseTotal .Greek v0_50 = 9873 := ⟨rfl, rfl⟩

/-- 2 Peter 3:9 (Pym 129, 12931). -/
def v0_51 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Beta, .Rho, .Alpha, .Delta, .Upsilon, .Nu, .Epsilon, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Beta, .Rho, .Alpha, .Delta, .Upsilon, .Tau, .Eta, .Tau, .Alpha],
    [.Eta, .Gamma, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Mu, .Eta],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Iota, .Alpha, .Nu],
    [.Chi, .Omega, .Rho, .Eta, .Sigma, .Alpha, .Iota]
  ]
theorem v0_51_pair : verseCount .Greek v0_51 = 129 ∧ verseTotal .Greek v0_51 = 12931 := ⟨rfl, rfl⟩

/-- 2 Peter 3:10 (Pym 119, 10949). -/
def v0_52 : VerseOf .Greek := [
    [.Eta, .Xi, .Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Kappa, .Lambda, .Epsilon, .Pi, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Eta],
    [.Omicron, .Iota],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota],
    [.Rho, .Omicron, .Iota, .Zeta, .Eta, .Delta, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Sigma, .Tau, .Omicron, .Iota, .Chi, .Epsilon, .Iota, .Alpha],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Upsilon, .Sigma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Alpha],
    [.Lambda, .Upsilon, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_52_pair : verseCount .Greek v0_52 = 119 ∧ verseTotal .Greek v0_52 = 10949 := ⟨rfl, rfl⟩

/-- 2 Peter 3:11 (Pym 80, 12105). -/
def v0_53 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Lambda, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Pi, .Omicron, .Tau, .Alpha, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon, .Iota],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Epsilon, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Rho, .Omicron, .Phi, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Sigma, .Epsilon, .Beta, .Epsilon, .Iota, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v0_53_pair : verseCount .Greek v0_53 = 80 ∧ verseTotal .Greek v0_53 = 12105 := ⟨rfl, rfl⟩

/-- 2 Peter 3:12 (Pym 112, 12756). -/
def v0_54 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Omicron, .Kappa, .Omega, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Pi, .Epsilon, .Upsilon, .Delta, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Delta, .Iota],
    [.Eta, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota],
    [.Pi, .Upsilon, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Lambda, .Upsilon, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Omicron, .Iota, .Chi, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Upsilon, .Sigma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Alpha],
    [.Tau, .Eta, .Kappa, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_54_pair : verseCount .Greek v0_54 = 112 ∧ verseTotal .Greek v0_54 = 12756 := ⟨rfl, rfl⟩

/-- 2 Peter 3:13 (Pym 83, 7296). -/
def v0_55 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Omicron, .Kappa, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Omicron, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Epsilon, .Iota]
  ]
theorem v0_55_pair : verseCount .Greek v0_55 = 83 ∧ verseTotal .Greek v0_55 = 7296 := ⟨rfl, rfl⟩

/-- 2 Peter 3:14 (Pym 77, 8745). -/
def v0_56 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Omicron, .Kappa, .Omega, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Pi, .Omicron, .Upsilon, .Delta, .Alpha, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Sigma, .Pi, .Iota, .Lambda, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Mu, .Omega, .Mu, .Eta, .Tau, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta]
  ]
theorem v0_56_pair : verseCount .Greek v0_56 = 77 ∧ verseTotal .Greek v0_56 = 8745 := ⟨rfl, rfl⟩

/-- 2 Peter 3:15 (Pym 115, 14515). -/
def v0_57 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .Nu],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .Nu],
    [.Eta, .Gamma, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Theta, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha, .Nu],
    [.Epsilon, .Gamma, .Rho, .Alpha, .Psi, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_57_pair : verseCount .Greek v0_57 = 115 ∧ verseTotal .Greek v0_57 = 14515 := ⟨rfl, rfl⟩

/-- 2 Peter 3:16 (Pym 151, 18116). -/
def v0_58 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Delta, .Upsilon, .Sigma, .Nu, .Omicron, .Eta, .Tau, .Alpha],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Alpha],
    [.Omicron, .Iota],
    [.Alpha, .Mu, .Alpha, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Sigma, .Tau, .Eta, .Rho, .Iota, .Kappa, .Tau, .Omicron, .Iota],
    [.Sigma, .Tau, .Rho, .Epsilon, .Beta, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Lambda, .Omicron, .Iota, .Pi, .Alpha, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Phi, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Iota, .Delta, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omega, .Lambda, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v0_58_pair : verseCount .Greek v0_58 = 151 ∧ verseTotal .Greek v0_58 = 18116 := ⟨rfl, rfl⟩

/-- 2 Peter 3:17 (Pym 100, 12916). -/
def v0_59 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Sigma, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Tau, .Eta],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Theta, .Epsilon, .Sigma, .Mu, .Omega, .Nu],
    [.Pi, .Lambda, .Alpha, .Nu, .Eta],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Pi, .Alpha, .Chi, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Pi, .Epsilon, .Sigma, .Eta, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Delta, .Iota, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Eta, .Rho, .Iota, .Gamma, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_59_pair : verseCount .Greek v0_59 = 100 ∧ verseTotal .Greek v0_59 = 12916 := ⟨rfl, rfl⟩

/-- 2 Peter 3:18 (Pym 99, 13606). -/
def v0_60 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Xi, .Alpha, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Omicron, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Eta],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Mu, .Eta, .Nu]
  ]
theorem v0_60_pair : verseCount .Greek v0_60 = 99 ∧ verseTotal .Greek v0_60 = 13606 := ⟨rfl, rfl⟩
