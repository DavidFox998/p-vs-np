/-!
# The Tapestry — NT 16-2Ti, part 1 of 1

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


/-- 2 Timothy 1:1 (Pym 76, 10117). -/
def v0_0 : VerseOf .Greek := [
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .Nu],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_0_pair : verseCount .Greek v0_0 = 76 ∧ verseTotal .Greek v0_0 = 10117 := ⟨rfl, rfl⟩

/-- 2 Timothy 1:2 (Pym 76, 11457). -/
def v0_1 : VerseOf .Greek := [
    [.Tau, .Iota, .Mu, .Omicron, .Theta, .Epsilon, .Omega],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omega],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omega],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Alpha, .Pi, .Omicron],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_1_pair : verseCount .Greek v0_1 = 76 ∧ verseTotal .Greek v0_1 = 11457 := ⟨rfl, rfl⟩

/-- 2 Timothy 1:3 (Pym 114, 16297). -/
def v0_2 : VerseOf .Greek := [
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Epsilon, .Chi, .Omega],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Omega],
    [.Lambda, .Alpha, .Tau, .Rho, .Epsilon, .Upsilon, .Omega],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Rho, .Omicron, .Gamma, .Omicron, .Nu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Alpha],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Delta, .Eta, .Sigma, .Epsilon, .Iota],
    [.Omega, .SigmaFinal],
    [.Alpha, .Delta, .Iota, .Alpha, .Lambda, .Epsilon, .Iota, .Pi, .Tau, .Omicron, .Nu],
    [.Epsilon, .Chi, .Omega],
    [.Tau, .Eta, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Mu, .Nu, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Delta, .Epsilon, .Eta, .Sigma, .Epsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal]
  ]
theorem v0_2_pair : verseCount .Greek v0_2 = 114 ∧ verseTotal .Greek v0_2 = 16297 := ⟨rfl, rfl⟩

/-- 2 Timothy 1:4 (Pym 53, 7881). -/
def v0_3 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Iota, .Pi, .Omicron, .Theta, .Omega, .Nu],
    [.Sigma, .Epsilon],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Mu, .Epsilon, .Mu, .Nu, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Omega, .Nu],
    [.Delta, .Alpha, .Kappa, .Rho, .Upsilon, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Chi, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Omega]
  ]
theorem v0_3_pair : verseCount .Greek v0_3 = 53 ∧ verseTotal .Greek v0_3 = 7881 := ⟨rfl, rfl⟩

/-- 2 Timothy 1:5 (Pym 116, 13948). -/
def v0_4 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Omicron, .Mu, .Nu, .Eta, .Sigma, .Iota, .Nu],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Alpha, .Nu, .Upsilon, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Tau, .Omicron, .Upsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Nu, .Omega, .Kappa, .Eta, .Sigma, .Epsilon, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Mu, .Alpha, .Mu, .Mu, .Eta],
    [.Sigma, .Omicron, .Upsilon],
    [.Lambda, .Omega, .Iota, .Delta, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Mu, .Eta, .Tau, .Rho, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Nu, .Iota, .Kappa, .Eta],
    [.Pi, .Epsilon, .Pi, .Epsilon, .Iota, .Sigma, .Mu, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Sigma, .Omicron, .Iota]
  ]
theorem v0_4_pair : verseCount .Greek v0_4 = 116 ∧ verseTotal .Greek v0_4 = 13948 := ⟨rfl, rfl⟩

/-- 2 Timothy 1:6 (Pym 88, 11981). -/
def v0_5 : VerseOf .Greek := [
    [.Delta, .Iota],
    [.Eta, .Nu],
    [.Alpha, .Iota, .Tau, .Iota, .Alpha, .Nu],
    [.Alpha, .Nu, .Alpha, .Mu, .Iota, .Mu, .Nu, .Eta, .Sigma, .Kappa, .Omega],
    [.Sigma, .Epsilon],
    [.Alpha, .Nu, .Alpha, .Zeta, .Omega, .Pi, .Upsilon, .Rho, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Chi, .Alpha, .Rho, .Iota, .Sigma, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Theta, .Epsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Omega, .Nu],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_5_pair : verseCount .Greek v0_5 = 88 ∧ verseTotal .Greek v0_5 = 11981 := ⟨rfl, rfl⟩

/-- 2 Timothy 1:7 (Pym 68, 7113). -/
def v0_6 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Delta, .Epsilon, .Iota, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omega, .Phi, .Rho, .Omicron, .Nu, .Iota, .Sigma, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_6_pair : verseCount .Greek v0_6 = 68 ∧ verseTotal .Greek v0_6 = 7113 := ⟨rfl, rfl⟩

/-- 2 Timothy 1:8 (Pym 106, 13229). -/
def v0_7 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Pi, .Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Theta, .Eta, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Epsilon, .Mu, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Epsilon, .Sigma, .Mu, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Alpha, .Kappa, .Omicron, .Pi, .Alpha, .Theta, .Eta, .Sigma, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omega],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_7_pair : verseCount .Greek v0_7 = 106 ∧ verseTotal .Greek v0_7 = 13229 := ⟨rfl, rfl⟩

/-- 2 Timothy 1:9 (Pym 127, 15120). -/
def v0_8 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Sigma, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Lambda, .Eta, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Gamma, .Iota, .Alpha],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Eta, .Mu, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Iota, .Delta, .Iota, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .Theta, .Epsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Theta, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron],
    [.Chi, .Rho, .Omicron, .Nu, .Omega, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omega, .Nu]
  ]
theorem v0_8_pair : verseCount .Greek v0_8 = 127 ∧ verseTotal .Greek v0_8 = 15120 := ⟨rfl, rfl⟩

/-- 2 Timothy 1:10 (Pym 129, 17509). -/
def v0_9 : VerseOf .Greek := [
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Theta, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Nu, .Upsilon, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Phi, .Alpha, .Nu, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Gamma, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Phi, .Omega, .Tau, .Iota, .Sigma, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Theta, .Alpha, .Rho, .Sigma, .Iota, .Alpha, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_9_pair : verseCount .Greek v0_9 = 129 ∧ verseTotal .Greek v0_9 = 17509 := ⟨rfl, rfl⟩

/-- 2 Timothy 1:11 (Pym 43, 3681). -/
def v0_10 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Tau, .Epsilon, .Theta, .Eta, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Kappa, .Eta, .Rho, .Upsilon, .Xi],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .SigmaFinal]
  ]
theorem v0_10_pair : verseCount .Greek v0_10 = 43 ∧ verseTotal .Greek v0_10 = 3681 := ⟨rfl, rfl⟩

/-- 2 Timothy 1:12 (Pym 127, 12770). -/
def v0_11 : VerseOf .Greek := [
    [.Delta, .Iota],
    [.Eta, .Nu],
    [.Alpha, .Iota, .Tau, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Sigma, .Chi, .Omega],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Omicron, .Mu, .Alpha, .Iota],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Omega],
    [.Pi, .Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Pi, .Epsilon, .Iota, .Sigma, .Mu, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Theta, .Eta, .Kappa, .Eta, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Xi, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu]
  ]
theorem v0_11_pair : verseCount .Greek v0_11 = 127 ∧ verseTotal .Greek v0_11 = 12770 := ⟨rfl, rfl⟩

/-- 2 Timothy 1:13 (Pym 76, 11987). -/
def v0_12 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Omicron, .Tau, .Upsilon, .Pi, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Chi, .Epsilon],
    [.Upsilon, .Gamma, .Iota, .Alpha, .Iota, .Nu, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omega, .Nu],
    [.Omega, .Nu],
    [.Pi, .Alpha, .Rho],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Tau, .Eta],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_12_pair : verseCount .Greek v0_12 = 76 ∧ verseTotal .Greek v0_12 = 11987 := ⟨rfl, rfl⟩

/-- 2 Timothy 1:14 (Pym 61, 5678). -/
def v0_13 : VerseOf .Greek := [
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Lambda, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Theta, .Eta, .Kappa, .Eta, .Nu],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Xi, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu]
  ]
theorem v0_13_pair : verseCount .Greek v0_13 = 61 ∧ verseTotal .Greek v0_13 = 5678 := ⟨rfl, rfl⟩

/-- 2 Timothy 1:15 (Pym 69, 7722). -/
def v0_14 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Rho, .Alpha, .Phi, .Eta, .Sigma, .Alpha, .Nu],
    [.Mu, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Sigma, .Iota, .Alpha],
    [.Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Phi, .Upsilon, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Mu, .Omicron, .Gamma, .Epsilon, .Nu, .Eta, .SigmaFinal]
  ]
theorem v0_14_pair : verseCount .Greek v0_14 = 69 ∧ verseTotal .Greek v0_14 = 7722 := ⟨rfl, rfl⟩

/-- 2 Timothy 1:16 (Pym 80, 11050). -/
def v0_15 : VerseOf .Greek := [
    [.Delta, .Omega, .Eta],
    [.Epsilon, .Lambda, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Eta, .Sigma, .Iota, .Phi, .Omicron, .Rho, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Kappa, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .Kappa, .Iota, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Alpha, .Nu, .Epsilon, .Psi, .Upsilon, .Xi, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Lambda, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Theta, .Eta]
  ]
theorem v0_15_pair : verseCount .Greek v0_15 = 80 ∧ verseTotal .Greek v0_15 = 11050 := ⟨rfl, rfl⟩

/-- 2 Timothy 1:17 (Pym 46, 4542). -/
def v0_16 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Rho, .Omega, .Mu, .Eta],
    [.Sigma, .Pi, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .SigmaFinal],
    [.Epsilon, .Zeta, .Eta, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Nu]
  ]
theorem v0_16_pair : verseCount .Greek v0_16 = 46 ∧ verseTotal .Greek v0_16 = 4542 := ⟨rfl, rfl⟩

/-- 2 Timothy 1:18 (Pym 91, 10517). -/
def v0_17 : VerseOf .Greek := [
    [.Delta, .Omega, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Sigma, .Alpha],
    [.Epsilon, .Nu],
    [.Epsilon, .Phi, .Epsilon, .Sigma, .Omega],
    [.Delta, .Iota, .Eta, .Kappa, .Omicron, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Beta, .Epsilon, .Lambda, .Tau, .Iota, .Omicron, .Nu],
    [.Sigma, .Upsilon],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_17_pair : verseCount .Greek v0_17 = 91 ∧ verseTotal .Greek v0_17 = 10517 := ⟨rfl, rfl⟩

/-- 2 Timothy 2:1 (Pym 48, 7590). -/
def v0_18 : VerseOf .Greek := [
    [.Sigma, .Upsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Delta, .Upsilon, .Nu, .Alpha, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Iota],
    [.Tau, .Eta],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_18_pair : verseCount .Greek v0_18 = 48 ∧ verseTotal .Greek v0_18 = 7590 := ⟨rfl, rfl⟩

/-- 2 Timothy 2:2 (Pym 100, 10989). -/
def v0_19 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Rho],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omega, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Theta, .Omicron, .Upsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Iota, .Kappa, .Alpha, .Nu, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Alpha, .Xi, .Alpha, .Iota]
  ]
theorem v0_19_pair : verseCount .Greek v0_19 = 100 ∧ verseTotal .Greek v0_19 = 10989 := ⟨rfl, rfl⟩

/-- 2 Timothy 2:3 (Pym 43, 7040). -/
def v0_20 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Alpha, .Kappa, .Omicron, .Pi, .Alpha, .Theta, .Eta, .Sigma, .Omicron, .Nu],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Omicron, .SigmaFinal],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Iota, .Omega, .Tau, .Eta, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_20_pair : verseCount .Greek v0_20 = 43 ∧ verseTotal .Greek v0_20 = 7040 := ⟨rfl, rfl⟩

/-- 2 Timothy 2:4 (Pym 77, 8558). -/
def v0_21 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Mu, .Pi, .Lambda, .Epsilon, .Kappa, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Iota, .Omicron, .Upsilon],
    [.Pi, .Rho, .Alpha, .Gamma, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Omega],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Omicron, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Iota],
    [.Alpha, .Rho, .Epsilon, .Sigma, .Eta]
  ]
theorem v0_21_pair : verseCount .Greek v0_21 = 77 ∧ verseTotal .Greek v0_21 = 8558 := ⟨rfl, rfl⟩

/-- 2 Timothy 2:5 (Pym 46, 4531). -/
def v0_22 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Theta, .Lambda, .Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Sigma, .Tau, .Epsilon, .Phi, .Alpha, .Nu, .Omicron, .Upsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Nu, .Omicron, .Mu, .Iota, .Mu, .Omega, .SigmaFinal],
    [.Alpha, .Theta, .Lambda, .Eta, .Sigma, .Eta]
  ]
theorem v0_22_pair : verseCount .Greek v0_22 = 46 ∧ verseTotal .Greek v0_22 = 4531 := ⟨rfl, rfl⟩

/-- 2 Timothy 2:6 (Pym 49, 6937). -/
def v0_23 : VerseOf .Greek := [
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Pi, .Iota, .Omega, .Nu, .Tau, .Alpha],
    [.Gamma, .Epsilon, .Omega, .Rho, .Gamma, .Omicron, .Nu],
    [.Delta, .Epsilon, .Iota],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omega, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota, .Nu]
  ]
theorem v0_23_pair : verseCount .Greek v0_23 = 49 ∧ verseTotal .Greek v0_23 = 6937 := ⟨rfl, rfl⟩

/-- 2 Timothy 2:7 (Pym 41, 4627). -/
def v0_24 : VerseOf .Greek := [
    [.Nu, .Omicron, .Epsilon, .Iota],
    [.Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Sigma, .Omicron, .Iota],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu]
  ]
theorem v0_24_pair : verseCount .Greek v0_24 = 41 ∧ verseTotal .Greek v0_24 = 4627 := ⟨rfl, rfl⟩

/-- 2 Timothy 2:8 (Pym 76, 7344). -/
def v0_25 : VerseOf .Greek := [
    [.Mu, .Nu, .Eta, .Mu, .Omicron, .Nu, .Epsilon, .Upsilon, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Epsilon, .Gamma, .Eta, .Gamma, .Epsilon, .Rho, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Epsilon, .Kappa],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_25_pair : verseCount .Greek v0_25 = 76 ∧ verseTotal .Greek v0_25 = 7344 := ⟨rfl, rfl⟩

/-- 2 Timothy 2:9 (Pym 59, 8152). -/
def v0_26 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Omega],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Pi, .Alpha, .Theta, .Omega],
    [.Mu, .Epsilon, .Chi, .Rho, .Iota],
    [.Delta, .Epsilon, .Sigma, .Mu, .Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Upsilon, .Rho, .Gamma, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Delta, .Epsilon, .Delta, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_26_pair : verseCount .Greek v0_26 = 59 ∧ verseTotal .Greek v0_26 = 8152 := ⟨rfl, rfl⟩

/-- 2 Timothy 2:10 (Pym 94, 15209). -/
def v0_27 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Upsilon, .Pi, .Omicron, .Mu, .Epsilon, .Nu, .Omega],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Kappa, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Upsilon, .Chi, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_27_pair : verseCount .Greek v0_27 = 94 ∧ verseTotal .Greek v0_27 = 15209 := ⟨rfl, rfl⟩

/-- 2 Timothy 2:11 (Pym 42, 3394). -/
def v0_28 : VerseOf .Greek := [
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Omicron, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Zeta, .Eta, .Sigma, .Omicron, .Mu, .Epsilon, .Nu]
  ]
theorem v0_28_pair : verseCount .Greek v0_28 = 42 ∧ verseTotal .Greek v0_28 = 3394 := ⟨rfl, rfl⟩

/-- 2 Timothy 2:12 (Pym 63, 4308). -/
def v0_29 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Upsilon, .Pi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Mu, .Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota],
    [.Alpha, .Rho, .Nu, .Eta, .Sigma, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Rho, .Nu, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_29_pair : verseCount .Greek v0_29 = 63 ∧ verseTotal .Greek v0_29 = 4308 := ⟨rfl, rfl⟩

/-- 2 Timothy 2:13 (Pym 55, 5143). -/
def v0_30 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Alpha, .Rho, .Nu, .Eta, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota]
  ]
theorem v0_30_pair : verseCount .Greek v0_30 = 55 ∧ verseTotal .Greek v0_30 = 5143 := ⟨rfl, rfl⟩

/-- 2 Timothy 2:14 (Pym 99, 13276). -/
def v0_31 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Upsilon, .Pi, .Omicron, .Mu, .Iota, .Mu, .Nu, .Eta, .Sigma, .Kappa, .Epsilon],
    [.Delta, .Iota, .Alpha, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Mu, .Alpha, .Chi, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Pi],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Chi, .Rho, .Eta, .Sigma, .Iota, .Mu, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Tau, .Rho, .Omicron, .Phi, .Eta],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu, .Tau, .Omega, .Nu]
  ]
theorem v0_31_pair : verseCount .Greek v0_31 = 99 ∧ verseTotal .Greek v0_31 = 13276 := ⟨rfl, rfl⟩

/-- 2 Timothy 2:15 (Pym 89, 10359). -/
def v0_32 : VerseOf .Greek := [
    [.Sigma, .Pi, .Omicron, .Upsilon, .Delta, .Alpha, .Sigma, .Omicron, .Nu],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Tau, .Eta, .Nu],
    [.Alpha, .Nu, .Epsilon, .Pi, .Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Tau, .Omicron, .Nu],
    [.Omicron, .Rho, .Theta, .Omicron, .Tau, .Omicron, .Mu, .Omicron, .Upsilon, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_32_pair : verseCount .Greek v0_32 = 89 ∧ verseTotal .Greek v0_32 = 10359 := ⟨rfl, rfl⟩

/-- 2 Timothy 2:16 (Pym 64, 6547). -/
def v0_33 : VerseOf .Greek := [
    [.Tau, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Beta, .Epsilon, .Beta, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Epsilon, .Nu, .Omicron, .Phi, .Omega, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Iota, .Sigma, .Tau, .Alpha, .Sigma, .Omicron],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Rho, .Omicron, .Kappa, .Omicron, .Psi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Sigma, .Epsilon, .Beta, .Epsilon, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_33_pair : verseCount .Greek v0_33 = 64 ∧ verseTotal .Greek v0_33 = 6547 := ⟨rfl, rfl⟩

/-- 2 Timothy 2:17 (Pym 59, 6835). -/
def v0_34 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Gamma, .Alpha, .Gamma, .Gamma, .Rho, .Alpha, .Iota, .Nu, .Alpha],
    [.Nu, .Omicron, .Mu, .Eta, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Iota],
    [.Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Nu, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Iota, .Lambda, .Eta, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_34_pair : verseCount .Greek v0_34 = 59 ∧ verseTotal .Greek v0_34 = 6835 := ⟨rfl, rfl⟩

/-- 2 Timothy 2:18 (Pym 89, 7958). -/
def v0_35 : VerseOf .Greek := [
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Eta, .Sigma, .Tau, .Omicron, .Chi, .Eta, .Sigma, .Alpha, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .Nu],
    [.Eta, .Delta, .Eta],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Tau, .Rho, .Epsilon, .Pi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Tau, .Iota, .Nu, .Omega, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_35_pair : verseCount .Greek v0_35 = 89 ∧ verseTotal .Greek v0_35 = 7958 := ⟨rfl, rfl⟩

/-- 2 Timothy 2:19 (Pym 127, 16974). -/
def v0_36 : VerseOf .Greek := [
    [.Omicron],
    [.Mu, .Epsilon, .Nu, .Tau, .Omicron, .Iota],
    [.Sigma, .Tau, .Epsilon, .Rho, .Epsilon, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Mu, .Epsilon, .Lambda, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .Delta, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Epsilon, .Gamma, .Nu, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Eta, .Tau, .Omega],
    [.Alpha, .Pi, .Omicron],
    [.Alpha, .Delta, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Zeta, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_36_pair : verseCount .Greek v0_36 = 127 ∧ verseTotal .Greek v0_36 = 16974 := ⟨rfl, rfl⟩

/-- 2 Timothy 2:20 (Pym 100, 6981). -/
def v0_37 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Delta, .Epsilon],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Sigma, .Kappa, .Epsilon, .Upsilon, .Eta],
    [.Chi, .Rho, .Upsilon, .Sigma, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Xi, .Upsilon, .Lambda, .Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Sigma, .Tau, .Rho, .Alpha, .Kappa, .Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Iota, .Mu, .Eta, .Nu],
    [.Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Tau, .Iota, .Mu, .Iota, .Alpha, .Nu]
  ]
theorem v0_37_pair : verseCount .Greek v0_37 = 100 ∧ verseTotal .Greek v0_37 = 6981 := ⟨rfl, rfl⟩

/-- 2 Timothy 2:21 (Pym 108, 11670). -/
def v0_38 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Eta],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Sigma, .Kappa, .Epsilon, .Upsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Iota, .Mu, .Eta, .Nu],
    [.Eta, .Gamma, .Iota, .Alpha, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Chi, .Rho, .Eta, .Sigma, .Tau, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Delta, .Epsilon, .Sigma, .Pi, .Omicron, .Tau, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Eta, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Nu]
  ]
theorem v0_38_pair : verseCount .Greek v0_38 = 108 ∧ verseTotal .Greek v0_38 = 11670 := ⟨rfl, rfl⟩

/-- 2 Timothy 2:22 (Pym 111, 11184). -/
def v0_39 : VerseOf .Greek := [
    [.Tau, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Nu, .Epsilon, .Omega, .Tau, .Epsilon, .Rho, .Iota, .Kappa, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Phi, .Epsilon, .Upsilon, .Gamma, .Epsilon],
    [.Delta, .Iota, .Omega, .Kappa, .Epsilon],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_39_pair : verseCount .Greek v0_39 = 111 ∧ verseTotal .Greek v0_39 = 11184 := ⟨rfl, rfl⟩

/-- 2 Timothy 2:23 (Pym 60, 8212). -/
def v0_40 : VerseOf .Greek := [
    [.Tau, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Mu, .Omega, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Alpha, .Iota, .Delta, .Epsilon, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Zeta, .Eta, .Tau, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Iota, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Delta, .Omega, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Gamma, .Epsilon, .Nu, .Nu, .Omega, .Sigma, .Iota],
    [.Mu, .Alpha, .Chi, .Alpha, .SigmaFinal]
  ]
theorem v0_40_pair : verseCount .Greek v0_40 = 60 ∧ verseTotal .Greek v0_40 = 8212 := ⟨rfl, rfl⟩

/-- 2 Timothy 2:24 (Pym 71, 5202). -/
def v0_41 : VerseOf .Greek := [
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Delta, .Epsilon, .Iota],
    [.Mu, .Alpha, .Chi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Eta, .Pi, .Iota, .Omicron, .Nu],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Alpha, .Kappa, .Tau, .Iota, .Kappa, .Omicron, .Nu],
    [.Alpha, .Nu, .Epsilon, .Xi, .Iota, .Kappa, .Alpha, .Kappa, .Omicron, .Nu]
  ]
theorem v0_41_pair : verseCount .Greek v0_41 = 71 ∧ verseTotal .Greek v0_41 = 5202 := ⟨rfl, rfl⟩

/-- 2 Timothy 2:25 (Pym 90, 9474). -/
def v0_42 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Pi, .Rho, .Alpha, .Upsilon, .Tau, .Eta, .Tau, .Iota],
    [.Pi, .Alpha, .Iota, .Delta, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Iota, .Delta, .Iota, .Alpha, .Tau, .Iota, .Theta, .Epsilon, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta, .Pi, .Omicron, .Tau, .Epsilon],
    [.Delta, .Omega, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Iota, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_42_pair : verseCount .Greek v0_42 = 90 ∧ verseTotal .Greek v0_42 = 9474 := ⟨rfl, rfl⟩

/-- 2 Timothy 2:26 (Pym 72, 8146). -/
def v0_43 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Nu, .Eta, .Psi, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Gamma, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Epsilon, .Zeta, .Omega, .Gamma, .Rho, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Upsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha]
  ]
theorem v0_43_pair : verseCount .Greek v0_43 = 72 ∧ verseTotal .Greek v0_43 = 8146 := ⟨rfl, rfl⟩

/-- 2 Timothy 3:1 (Pym 58, 6554). -/
def v0_44 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Nu, .Sigma, .Tau, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Iota],
    [.Chi, .Alpha, .Lambda, .Epsilon, .Pi, .Omicron, .Iota]
  ]
theorem v0_44_pair : verseCount .Greek v0_44 = 58 ∧ verseTotal .Greek v0_44 = 6554 := ⟨rfl, rfl⟩

/-- 2 Timothy 3:2 (Pym 97, 9745). -/
def v0_45 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota],
    [.Phi, .Iota, .Lambda, .Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Phi, .Iota, .Lambda, .Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Omicron, .Iota],
    [.Alpha, .Lambda, .Alpha, .Zeta, .Omicron, .Nu, .Epsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Eta, .Phi, .Alpha, .Nu, .Omicron, .Iota],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Omicron, .Iota],
    [.Gamma, .Omicron, .Nu, .Epsilon, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Pi, .Epsilon, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Iota],
    [.Alpha, .Nu, .Omicron, .Sigma, .Iota, .Omicron, .Iota]
  ]
theorem v0_45_pair : verseCount .Greek v0_45 = 97 ∧ verseTotal .Greek v0_45 = 9745 := ⟨rfl, rfl⟩

/-- 2 Timothy 3:3 (Pym 50, 2992). -/
def v0_46 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Tau, .Omicron, .Rho, .Gamma, .Omicron, .Iota],
    [.Alpha, .Sigma, .Pi, .Omicron, .Nu, .Delta, .Omicron, .Iota],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .Iota],
    [.Alpha, .Kappa, .Rho, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Iota],
    [.Alpha, .Phi, .Iota, .Lambda, .Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Iota]
  ]
theorem v0_46_pair : verseCount .Greek v0_46 = 50 ∧ verseTotal .Greek v0_46 = 2992 := ⟨rfl, rfl⟩

/-- 2 Timothy 3:4 (Pym 52, 5650). -/
def v0_47 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Delta, .Omicron, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Pi, .Epsilon, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Epsilon, .Tau, .Upsilon, .Phi, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Phi, .Iota, .Lambda, .Eta, .Delta, .Omicron, .Nu, .Omicron, .Iota],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Eta],
    [.Phi, .Iota, .Lambda, .Omicron, .Theta, .Epsilon, .Omicron, .Iota]
  ]
theorem v0_47_pair : verseCount .Greek v0_47 = 52 ∧ verseTotal .Greek v0_47 = 5650 := ⟨rfl, rfl⟩

/-- 2 Timothy 3:5 (Pym 69, 8877). -/
def v0_48 : VerseOf .Greek := [
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Omicron, .Rho, .Phi, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Upsilon, .Sigma, .Epsilon, .Beta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Delta, .Epsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Eta, .Rho, .Nu, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Tau, .Rho, .Epsilon, .Pi, .Omicron, .Upsilon]
  ]
theorem v0_48_pair : verseCount .Greek v0_48 = 69 ∧ verseTotal .Greek v0_48 = 8877 := ⟨rfl, rfl⟩

/-- 2 Timothy 3:6 (Pym 114, 11451). -/
def v0_49 : VerseOf .Greek := [
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Epsilon, .Nu, .Delta, .Upsilon, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota, .Chi, .Mu, .Alpha, .Lambda, .Omega, .Tau, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha, .Rho, .Iota, .Alpha],
    [.Sigma, .Epsilon, .Sigma, .Omega, .Rho, .Epsilon, .Upsilon, .Mu, .Epsilon, .Nu, .Alpha],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Alpha],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Kappa, .Iota, .Lambda, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v0_49_pair : verseCount .Greek v0_49 = 114 ∧ verseTotal .Greek v0_49 = 11451 := ⟨rfl, rfl⟩

/-- 2 Timothy 3:7 (Pym 62, 4268). -/
def v0_50 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Mu, .Alpha, .Nu, .Theta, .Alpha, .Nu, .Omicron, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta, .Delta, .Epsilon, .Pi, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Nu, .Alpha]
  ]
theorem v0_50_pair : verseCount .Greek v0_50 = 62 ∧ verseTotal .Greek v0_50 = 4268 := ⟨rfl, rfl⟩

/-- 2 Timothy 3:8 (Pym 124, 12684). -/
def v0_51 : VerseOf .Greek := [
    [.Omicron, .Nu],
    [.Tau, .Rho, .Omicron, .Pi, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Iota, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Mu, .Beta, .Rho, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Alpha, .Nu, .Theta, .Iota, .Sigma, .Tau, .Alpha, .Nu, .Tau, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Phi, .Theta, .Alpha, .Rho, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Delta, .Omicron, .Kappa, .Iota, .Mu, .Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_51_pair : verseCount .Greek v0_51 = 124 ∧ verseTotal .Greek v0_51 = 12684 := ⟨rfl, rfl⟩

/-- 2 Timothy 3:9 (Pym 76, 8047). -/
def v0_52 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Kappa, .Omicron, .Psi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu],
    [.Eta],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Nu, .Omicron, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Kappa, .Delta, .Eta, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omega, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron]
  ]
theorem v0_52_pair : verseCount .Greek v0_52 = 76 ∧ verseTotal .Greek v0_52 = 8047 := ⟨rfl, rfl⟩

/-- 2 Timothy 3:10 (Pym 86, 8154). -/
def v0_53 : VerseOf .Greek := [
    [.Sigma, .Upsilon],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Eta],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Iota, .Alpha],
    [.Tau, .Eta],
    [.Alpha, .Gamma, .Omega, .Gamma, .Eta],
    [.Tau, .Eta],
    [.Pi, .Rho, .Omicron, .Theta, .Epsilon, .Sigma, .Epsilon, .Iota],
    [.Tau, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Tau, .Eta],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Iota, .Alpha],
    [.Tau, .Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Tau, .Eta],
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta]
  ]
theorem v0_53_pair : verseCount .Greek v0_53 = 86 ∧ verseTotal .Greek v0_53 = 8154 := ⟨rfl, rfl⟩

/-- 2 Timothy 3:11 (Pym 116, 13089). -/
def v0_54 : VerseOf .Greek := [
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Omega, .Gamma, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Theta, .Eta, .Mu, .Alpha, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota, .Alpha],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Alpha, .Nu, .Tau, .Iota, .Omicron, .Chi, .Epsilon, .Iota, .Alpha],
    [.Epsilon, .Nu],
    [.Iota, .Kappa, .Omicron, .Nu, .Iota, .Omega],
    [.Epsilon, .Nu],
    [.Lambda, .Upsilon, .Sigma, .Tau, .Rho, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Iota, .Omega, .Gamma, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Eta, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Mu, .Epsilon],
    [.Epsilon, .Rho, .Rho, .Upsilon, .Sigma, .Alpha, .Tau, .Omicron],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal]
  ]
theorem v0_54_pair : verseCount .Greek v0_54 = 116 ∧ verseTotal .Greek v0_54 = 13089 := ⟨rfl, rfl⟩

/-- 2 Timothy 3:12 (Pym 56, 7917). -/
def v0_55 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Theta, .Epsilon, .Lambda, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Zeta, .Eta, .Nu],
    [.Epsilon, .Upsilon, .Sigma, .Epsilon, .Beta, .Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Delta, .Iota, .Omega, .Chi, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_55_pair : verseCount .Greek v0_55 = 56 ∧ verseTotal .Greek v0_55 = 7917 := ⟨rfl, rfl⟩

/-- 2 Timothy 3:13 (Pym 70, 7887). -/
def v0_56 : VerseOf .Greek := [
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Omicron, .Eta, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Kappa, .Omicron, .Psi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .Nu],
    [.Pi, .Lambda, .Alpha, .Nu, .Omega, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Lambda, .Alpha, .Nu, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v0_56_pair : verseCount .Greek v0_56 = 70 ∧ verseTotal .Greek v0_56 = 7887 := ⟨rfl, rfl⟩

/-- 2 Timothy 3:14 (Pym 51, 5618). -/
def v0_57 : VerseOf .Greek := [
    [.Sigma, .Upsilon],
    [.Delta, .Epsilon],
    [.Mu, .Epsilon, .Nu, .Epsilon],
    [.Epsilon, .Nu],
    [.Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Alpha, .Theta, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Omega, .Theta, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Delta, .Omega, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Iota, .Nu, .Omega, .Nu],
    [.Epsilon, .Mu, .Alpha, .Theta, .Epsilon, .SigmaFinal]
  ]
theorem v0_57_pair : verseCount .Greek v0_57 = 51 ∧ verseTotal .Greek v0_57 = 5618 := ⟨rfl, rfl⟩

/-- 2 Timothy 3:15 (Pym 89, 11329). -/
def v0_58 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Beta, .Rho, .Epsilon, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Alpha],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Alpha],
    [.Omicron, .Iota, .Delta, .Alpha, .SigmaFinal],
    [.Tau, .Alpha],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Nu, .Alpha],
    [.Sigma, .Epsilon],
    [.Sigma, .Omicron, .Phi, .Iota, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_58_pair : verseCount .Greek v0_58 = 89 ∧ verseTotal .Greek v0_58 = 11329 := ⟨rfl, rfl⟩

/-- 2 Timothy 3:16 (Pym 99, 9025). -/
def v0_59 : VerseOf .Greek := [
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Theta, .Epsilon, .Omicron, .Pi, .Nu, .Epsilon, .Upsilon, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Phi, .Epsilon, .Lambda, .Iota, .Mu, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Iota, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Mu, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Nu, .Omicron, .Rho, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Iota, .Delta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta]
  ]
theorem v0_59_pair : verseCount .Greek v0_59 = 99 ∧ verseTotal .Greek v0_59 = 9025 := ⟨rfl, rfl⟩

/-- 2 Timothy 3:17 (Pym 56, 5375). -/
def v0_60 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Rho, .Tau, .Iota, .Omicron, .SigmaFinal],
    [.Eta],
    [.Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Epsilon, .Xi, .Eta, .Rho, .Tau, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_60_pair : verseCount .Greek v0_60 = 56 ∧ verseTotal .Greek v0_60 = 5375 := ⟨rfl, rfl⟩

/-- 2 Timothy 4:1 (Pym 118, 13980). -/
def v0_61 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Mu, .Alpha, .Iota],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Iota, .Nu],
    [.Zeta, .Omega, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Pi, .Iota, .Phi, .Alpha, .Nu, .Epsilon, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_61_pair : verseCount .Greek v0_61 = 118 ∧ verseTotal .Greek v0_61 = 13980 := ⟨rfl, rfl⟩

/-- 2 Timothy 4:2 (Pym 91, 7888). -/
def v0_62 : VerseOf .Greek := [
    [.Kappa, .Eta, .Rho, .Upsilon, .Xi, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Eta, .Theta, .Iota],
    [.Epsilon, .Upsilon, .Kappa, .Alpha, .Iota, .Rho, .Omega, .SigmaFinal],
    [.Alpha, .Kappa, .Alpha, .Iota, .Rho, .Omega, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Xi, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Tau, .Iota, .Mu, .Eta, .Sigma, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Delta, .Alpha, .Chi, .Eta]
  ]
theorem v0_62_pair : verseCount .Greek v0_62 = 91 ∧ verseTotal .Greek v0_62 = 7888 := ⟨rfl, rfl⟩

/-- 2 Timothy 4:3 (Pym 129, 11934). -/
def v0_63 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Epsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Upsilon, .Gamma, .Iota, .Alpha, .Iota, .Nu, .Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu, .Epsilon, .Xi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha, .SigmaFinal],
    [.Iota, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Sigma, .Omega, .Rho, .Epsilon, .Upsilon, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Nu, .Eta, .Theta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Kappa, .Omicron, .Eta, .Nu]
  ]
theorem v0_63_pair : verseCount .Greek v0_63 = 129 ∧ verseTotal .Greek v0_63 = 11934 := ⟨rfl, rfl⟩

/-- 2 Timothy 4:4 (Pym 69, 7080). -/
def v0_64 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Mu, .Epsilon, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Kappa, .Omicron, .Eta, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Upsilon, .Theta, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Tau, .Rho, .Alpha, .Pi, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_64_pair : verseCount .Greek v0_64 = 69 ∧ verseTotal .Greek v0_64 = 7080 := ⟨rfl, rfl⟩

/-- 2 Timothy 4:5 (Pym 77, 6770). -/
def v0_65 : VerseOf .Greek := [
    [.Sigma, .Upsilon],
    [.Delta, .Epsilon],
    [.Nu, .Eta, .Phi, .Epsilon],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Pi, .Alpha, .Theta, .Eta, .Sigma, .Omicron, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Eta, .Rho, .Omicron, .Phi, .Omicron, .Rho, .Eta, .Sigma, .Omicron, .Nu]
  ]
theorem v0_65_pair : verseCount .Greek v0_65 = 77 ∧ verseTotal .Greek v0_65 = 6770 := ⟨rfl, rfl⟩

/-- 2 Timothy 4:6 (Pym 52, 5692). -/
def v0_66 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Eta, .Delta, .Eta],
    [.Sigma, .Pi, .Epsilon, .Nu, .Delta, .Omicron, .Mu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Lambda, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Phi, .Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Nu]
  ]
theorem v0_66_pair : verseCount .Greek v0_66 = 52 ∧ verseTotal .Greek v0_66 = 5692 := ⟨rfl, rfl⟩

/-- 2 Timothy 4:7 (Pym 56, 5738). -/
def v0_67 : VerseOf .Greek := [
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Alpha, .Gamma, .Omega, .Nu, .Alpha],
    [.Eta, .Gamma, .Omega, .Nu, .Iota, .Sigma, .Mu, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Rho, .Omicron, .Mu, .Omicron, .Nu],
    [.Tau, .Epsilon, .Tau, .Epsilon, .Lambda, .Epsilon, .Kappa, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Epsilon, .Tau, .Eta, .Rho, .Eta, .Kappa, .Alpha]
  ]
theorem v0_67_pair : verseCount .Greek v0_67 = 56 ∧ verseTotal .Greek v0_67 = 5738 := ⟨rfl, rfl⟩

/-- 2 Timothy 4:8 (Pym 146, 12261). -/
def v0_68 : VerseOf .Greek := [
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Mu, .Omicron, .Iota],
    [.Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Sigma, .Tau, .Epsilon, .Phi, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Mu, .Omicron, .Iota],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Omicron],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Tau, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Kappa, .Omicron, .Sigma, .Iota],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Pi, .Iota, .Phi, .Alpha, .Nu, .Epsilon, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_68_pair : verseCount .Greek v0_68 = 146 ∧ verseTotal .Greek v0_68 = 12261 := ⟨rfl, rfl⟩

/-- 2 Timothy 4:9 (Pym 27, 3585). -/
def v0_69 : VerseOf .Greek := [
    [.Sigma, .Pi, .Omicron, .Upsilon, .Delta, .Alpha, .Sigma, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Tau, .Alpha, .Chi, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_69_pair : verseCount .Greek v0_69 = 27 ∧ verseTotal .Greek v0_69 = 3585 := ⟨rfl, rfl⟩

/-- 2 Timothy 4:10 (Pym 101, 7462). -/
def v0_70 : VerseOf .Greek := [
    [.Delta, .Eta, .Mu, .Alpha, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Epsilon],
    [.Epsilon, .Gamma, .Kappa, .Alpha, .Tau, .Epsilon, .Lambda, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Upsilon, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Sigma, .Sigma, .Alpha, .Lambda, .Omicron, .Nu, .Iota, .Kappa, .Eta, .Nu],
    [.Kappa, .Rho, .Eta, .Sigma, .Kappa, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Alpha, .Tau, .Iota, .Alpha, .Nu],
    [.Tau, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Alpha, .Lambda, .Mu, .Alpha, .Tau, .Iota, .Alpha, .Nu]
  ]
theorem v0_70_pair : verseCount .Greek v0_70 = 101 ∧ verseTotal .Greek v0_70 = 7462 := ⟨rfl, rfl⟩

/-- 2 Timothy 4:11 (Pym 83, 8626). -/
def v0_71 : VerseOf .Greek := [
    [.Lambda, .Omicron, .Upsilon, .Kappa, .Alpha, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Rho, .Kappa, .Omicron, .Nu],
    [.Alpha, .Nu, .Alpha, .Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Alpha, .Gamma, .Epsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Upsilon, .Chi, .Rho, .Eta, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha, .Nu]
  ]
theorem v0_71_pair : verseCount .Greek v0_71 = 83 ∧ verseTotal .Greek v0_71 = 8626 := ⟨rfl, rfl⟩

/-- 2 Timothy 4:12 (Pym 27, 3136). -/
def v0_72 : VerseOf .Greek := [
    [.Tau, .Upsilon, .Chi, .Iota, .Kappa, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Phi, .Epsilon, .Sigma, .Omicron, .Nu]
  ]
theorem v0_72_pair : verseCount .Greek v0_72 = 27 ∧ verseTotal .Greek v0_72 = 3136 := ⟨rfl, rfl⟩

/-- 2 Timothy 4:13 (Pym 81, 7697). -/
def v0_73 : VerseOf .Greek := [
    [.Tau, .Omicron, .Nu],
    [.Phi, .Alpha, .Iota, .Lambda, .Omicron, .Nu, .Eta, .Nu],
    [.Omicron, .Nu],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Iota, .Pi, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Rho, .Omega, .Alpha, .Delta, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Kappa, .Alpha, .Rho, .Pi, .Omega],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Phi, .Epsilon, .Rho, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Alpha],
    [.Mu, .Alpha, .Lambda, .Iota, .Sigma, .Tau, .Alpha],
    [.Tau, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Mu, .Beta, .Rho, .Alpha, .Nu, .Alpha, .SigmaFinal]
  ]
theorem v0_73_pair : verseCount .Greek v0_73 = 81 ∧ verseTotal .Greek v0_73 = 7697 := ⟨rfl, rfl⟩

/-- 2 Timothy 4:14 (Pym 74, 8174). -/
def v0_74 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Epsilon, .Xi, .Alpha, .Nu, .Delta, .Rho, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Chi, .Alpha, .Lambda, .Kappa, .Epsilon, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Kappa, .Alpha],
    [.Epsilon, .Nu, .Epsilon, .Delta, .Epsilon, .Iota, .Xi, .Alpha, .Tau, .Omicron],
    [.Alpha, .Pi, .Omicron, .Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_74_pair : verseCount .Greek v0_74 = 74 ∧ verseTotal .Greek v0_74 = 8174 := ⟨rfl, rfl⟩

/-- 2 Timothy 4:15 (Pym 48, 5312). -/
def v0_75 : VerseOf .Greek := [
    [.Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Sigma, .Sigma, .Omicron, .Upsilon],
    [.Lambda, .Iota, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Nu, .Tau, .Epsilon, .Sigma, .Tau, .Eta],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_75_pair : verseCount .Greek v0_75 = 48 ∧ verseTotal .Greek v0_75 = 5312 := ⟨rfl, rfl⟩

/-- 2 Timothy 4:16 (Pym 79, 6545). -/
def v0_76 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Rho, .Omega, .Tau, .Eta],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omicron, .Gamma, .Iota, .Alpha],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Epsilon, .Gamma, .Kappa, .Alpha, .Tau, .Epsilon, .Lambda, .Iota, .Pi, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Theta, .Epsilon, .Iota, .Eta]
  ]
theorem v0_76_pair : verseCount .Greek v0_76 = 79 ∧ verseTotal .Greek v0_76 = 6545 := ⟨rfl, rfl⟩

/-- 2 Timothy 4:17 (Pym 116, 11315). -/
def v0_77 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Epsilon, .Delta, .Upsilon, .Nu, .Alpha, .Mu, .Omega, .Sigma, .Epsilon, .Nu],
    [.Mu, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Delta, .Iota],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Kappa, .Eta, .Rho, .Upsilon, .Gamma, .Mu, .Alpha],
    [.Pi, .Lambda, .Eta, .Rho, .Omicron, .Phi, .Omicron, .Rho, .Eta, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Rho, .Upsilon, .Sigma, .Theta, .Eta, .Nu],
    [.Epsilon, .Kappa],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Lambda, .Epsilon, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_77_pair : verseCount .Greek v0_77 = 116 ∧ verseTotal .Greek v0_77 = 11315 := ⟨rfl, rfl⟩

/-- 2 Timothy 4:18 (Pym 110, 14782). -/
def v0_78 : VerseOf .Greek := [
    [.Rho, .Upsilon, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Mu, .Epsilon],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omega, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Pi, .Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Iota, .Omicron, .Nu],
    [.Omega],
    [.Eta],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Omega, .Nu],
    [.Alpha, .Mu, .Eta, .Nu]
  ]
theorem v0_78_pair : verseCount .Greek v0_78 = 110 ∧ verseTotal .Greek v0_78 = 14782 := ⟨rfl, rfl⟩

/-- 2 Timothy 4:19 (Pym 44, 3636). -/
def v0_79 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Iota],
    [.Pi, .Rho, .Iota, .Sigma, .Kappa, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Upsilon, .Lambda, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Nu, .Eta, .Sigma, .Iota, .Phi, .Omicron, .Rho, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu]
  ]
theorem v0_79_pair : verseCount .Greek v0_79 = 44 ∧ verseTotal .Greek v0_79 = 3636 := ⟨rfl, rfl⟩

/-- 2 Timothy 4:20 (Pym 59, 5959). -/
def v0_80 : VerseOf .Greek := [
    [.Epsilon, .Rho, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon, .Iota, .Nu, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Kappa, .Omicron, .Rho, .Iota, .Nu, .Theta, .Omega],
    [.Tau, .Rho, .Omicron, .Phi, .Iota, .Mu, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Iota, .Pi, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Mu, .Iota, .Lambda, .Eta, .Tau, .Omega],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Alpha]
  ]
theorem v0_80_pair : verseCount .Greek v0_80 = 59 ∧ verseTotal .Greek v0_80 = 5959 := ⟨rfl, rfl⟩

/-- 2 Timothy 4:21 (Pym 90, 8244). -/
def v0_81 : VerseOf .Greek := [
    [.Sigma, .Pi, .Omicron, .Upsilon, .Delta, .Alpha, .Sigma, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron],
    [.Chi, .Epsilon, .Iota, .Mu, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Sigma, .Pi, .Alpha, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Sigma, .Epsilon],
    [.Epsilon, .Upsilon, .Beta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Upsilon, .Delta, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Lambda, .Alpha, .Upsilon, .Delta, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_81_pair : verseCount .Greek v0_81 = 90 ∧ verseTotal .Greek v0_81 = 8244 := ⟨rfl, rfl⟩

/-- 2 Timothy 4:22 (Pym 39, 6065). -/
def v0_82 : VerseOf .Greek := [
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Eta],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Theta],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_82_pair : verseCount .Greek v0_82 = 39 ∧ verseTotal .Greek v0_82 = 6065 := ⟨rfl, rfl⟩
