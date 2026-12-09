/-!
# The Tapestry — NT 15-1Ti, part 1 of 1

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


/-- 1 Timothy 1:1 (Pym 82, 12212). -/
def v0_0 : VerseOf .Greek := [
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Pi, .Iota, .Tau, .Alpha, .Gamma, .Eta, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_0_pair : verseCount .Greek v0_0 = 82 ∧ verseTotal .Greek v0_0 = 12212 := ⟨rfl, rfl⟩

/-- 1 Timothy 1:2 (Pym 83, 11995). -/
def v0_1 : VerseOf .Greek := [
    [.Tau, .Iota, .Mu, .Omicron, .Theta, .Epsilon, .Omega],
    [.Gamma, .Nu, .Eta, .Sigma, .Iota, .Omega],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omega],
    [.Epsilon, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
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
theorem v0_1_pair : verseCount .Greek v0_1 = 83 ∧ verseTotal .Greek v0_1 = 11995 := ⟨rfl, rfl⟩

/-- 1 Timothy 1:3 (Pym 95, 7300). -/
def v0_2 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha],
    [.Sigma, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Mu, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Phi, .Epsilon, .Sigma, .Omega],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Kappa, .Epsilon, .Delta, .Omicron, .Nu, .Iota, .Alpha, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Eta, .SigmaFinal],
    [.Tau, .Iota, .Sigma, .Iota, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota, .Nu]
  ]
theorem v0_2_pair : verseCount .Greek v0_2 = 95 ∧ verseTotal .Greek v0_2 = 7300 := ⟨rfl, rfl⟩

/-- 1 Timothy 1:4 (Pym 102, 8069). -/
def v0_3 : VerseOf .Greek := [
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Mu, .Upsilon, .Theta, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha, .Lambda, .Omicron, .Gamma, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Rho, .Alpha, .Nu, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Zeta, .Eta, .Tau, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Eta],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu, .Omicron, .Mu, .Iota, .Alpha, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota]
  ]
theorem v0_3_pair : verseCount .Greek v0_3 = 102 ∧ verseTotal .Greek v0_3 = 8069 := ⟨rfl, rfl⟩

/-- 1 Timothy 1:5 (Pym 90, 8539). -/
def v0_4 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Epsilon, .Kappa],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Delta, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Theta, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Nu, .Upsilon, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_4_pair : verseCount .Greek v0_4 = 90 ∧ verseTotal .Greek v0_4 = 8539 := ⟨rfl, rfl⟩

/-- 1 Timothy 1:6 (Pym 45, 4961). -/
def v0_5 : VerseOf .Greek := [
    [.Omega, .Nu],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Alpha, .Sigma, .Tau, .Omicron, .Chi, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Tau, .Rho, .Alpha, .Pi, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Tau, .Alpha, .Iota, .Omicron, .Lambda, .Omicron, .Gamma, .Iota, .Alpha, .Nu]
  ]
theorem v0_5_pair : verseCount .Greek v0_5 = 45 ∧ verseTotal .Greek v0_5 = 4961 := ⟨rfl, rfl⟩

/-- 1 Timothy 1:7 (Pym 77, 6264). -/
def v0_6 : VerseOf .Greek := [
    [.Theta, .Epsilon, .Lambda, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Nu, .Omicron, .Mu, .Omicron, .Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .Iota],
    [.Mu, .Eta],
    [.Nu, .Omicron, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Alpha],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Iota, .Nu, .Omega, .Nu],
    [.Delta, .Iota, .Alpha, .Beta, .Epsilon, .Beta, .Alpha, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_6_pair : verseCount .Greek v0_6 = 77 ∧ verseTotal .Greek v0_6 = 6264 := ⟨rfl, rfl⟩

/-- 1 Timothy 1:8 (Pym 46, 5686). -/
def v0_7 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Nu, .Omicron, .Mu, .Iota, .Mu, .Omega, .SigmaFinal],
    [.Chi, .Rho, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v0_7_pair : verseCount .Greek v0_7 = 46 ∧ verseTotal .Greek v0_7 = 5686 := ⟨rfl, rfl⟩

/-- 1 Timothy 1:9 (Pym 129, 13895). -/
def v0_8 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Delta, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Omicron, .Tau, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Kappa, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Alpha, .Nu, .Omicron, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Kappa, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Sigma, .Epsilon, .Beta, .Epsilon, .Sigma, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Omicron, .Sigma, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Epsilon, .Beta, .Eta, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .Lambda, .Omega, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta, .Tau, .Rho, .Omicron, .Lambda, .Omega, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Omicron, .Phi, .Omicron, .Nu, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_8_pair : verseCount .Greek v0_8 = 129 ∧ verseTotal .Greek v0_8 = 13895 := ⟨rfl, rfl⟩

/-- 1 Timothy 1:10 (Pym 96, 8363). -/
def v0_9 : VerseOf .Greek := [
    [.Pi, .Omicron, .Rho, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Sigma, .Epsilon, .Nu, .Omicron, .Kappa, .Omicron, .Iota, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha, .Pi, .Omicron, .Delta, .Iota, .Sigma, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Psi, .Epsilon, .Upsilon, .Sigma, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Omicron, .Rho, .Kappa, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Tau, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Tau, .Eta],
    [.Upsilon, .Gamma, .Iota, .Alpha, .Iota, .Nu, .Omicron, .Upsilon, .Sigma, .Eta],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Iota, .Alpha],
    [.Alpha, .Nu, .Tau, .Iota, .Kappa, .Epsilon, .Iota, .Tau, .Alpha, .Iota]
  ]
theorem v0_9_pair : verseCount .Greek v0_9 = 96 ∧ verseTotal .Greek v0_9 = 8363 := ⟨rfl, rfl⟩

/-- 1 Timothy 1:11 (Pym 53, 5960). -/
def v0_10 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Theta, .Eta, .Nu],
    [.Epsilon, .Gamma, .Omega]
  ]
theorem v0_10_pair : verseCount .Greek v0_10 = 53 ∧ verseTotal .Greek v0_10 = 5960 := ⟨rfl, rfl⟩

/-- 1 Timothy 1:12 (Pym 84, 13783). -/
def v0_11 : VerseOf .Greek := [
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Epsilon, .Chi, .Omega],
    [.Tau, .Omega],
    [.Epsilon, .Nu, .Delta, .Upsilon, .Nu, .Alpha, .Mu, .Omega, .Sigma, .Alpha, .Nu, .Tau, .Iota],
    [.Mu, .Epsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Eta, .Mu, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Mu, .Epsilon],
    [.Eta, .Gamma, .Eta, .Sigma, .Alpha, .Tau, .Omicron],
    [.Theta, .Epsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha, .Nu]
  ]
theorem v0_11_pair : verseCount .Greek v0_11 = 84 ∧ verseTotal .Greek v0_11 = 13783 := ⟨rfl, rfl⟩

/-- 1 Timothy 1:13 (Pym 80, 7356). -/
def v0_12 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Omicron, .Nu, .Tau, .Alpha],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Omega, .Kappa, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Beta, .Rho, .Iota, .Sigma, .Tau, .Eta, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Eta, .Lambda, .Epsilon, .Eta, .Theta, .Eta, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Gamma, .Nu, .Omicron, .Omega, .Nu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha],
    [.Epsilon, .Nu],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Iota, .Alpha]
  ]
theorem v0_12_pair : verseCount .Greek v0_12 = 80 ∧ verseTotal .Greek v0_12 = 7356 := ⟨rfl, rfl⟩

/-- 1 Timothy 1:14 (Pym 71, 10203). -/
def v0_13 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Epsilon, .Rho, .Epsilon, .Pi, .Lambda, .Epsilon, .Omicron, .Nu, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Eta],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_13_pair : verseCount .Greek v0_13 = 71 ∧ verseTotal .Greek v0_13 = 10203 := ⟨rfl, rfl⟩

/-- 1 Timothy 1:15 (Pym 96, 13558). -/
def v0_14 : VerseOf .Greek := [
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Delta, .Omicron, .Chi, .Eta, .SigmaFinal],
    [.Alpha, .Xi, .Iota, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Omega, .Sigma, .Alpha, .Iota],
    [.Omega, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Epsilon, .Gamma, .Omega]
  ]
theorem v0_14_pair : verseCount .Greek v0_14 = 96 ∧ verseTotal .Greek v0_14 = 13558 := ⟨rfl, rfl⟩

/-- 1 Timothy 1:16 (Pym 131, 17991). -/
def v0_15 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Eta, .Lambda, .Epsilon, .Eta, .Theta, .Eta, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Pi, .Rho, .Omega, .Tau, .Omega],
    [.Epsilon, .Nu, .Delta, .Epsilon, .Iota, .Xi, .Eta, .Tau, .Alpha, .Iota],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron, .Tau, .Upsilon, .Pi, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Omega, .Nu],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu]
  ]
theorem v0_15_pair : verseCount .Greek v0_15 = 131 ∧ verseTotal .Greek v0_15 = 17991 := ⟨rfl, rfl⟩

/-- 1 Timothy 1:17 (Pym 77, 14716). -/
def v0_16 : VerseOf .Greek := [
    [.Tau, .Omega],
    [.Delta, .Epsilon],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Omega, .Nu],
    [.Alpha, .Phi, .Theta, .Alpha, .Rho, .Tau, .Omega],
    [.Alpha, .Omicron, .Rho, .Alpha, .Tau, .Omega],
    [.Mu, .Omicron, .Nu, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Tau, .Iota, .Mu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Omega, .Nu],
    [.Alpha, .Mu, .Eta, .Nu]
  ]
theorem v0_16_pair : verseCount .Greek v0_16 = 77 ∧ verseTotal .Greek v0_16 = 14716 := ⟨rfl, rfl⟩

/-- 1 Timothy 1:18 (Pym 115, 10770). -/
def v0_17 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Tau, .Iota, .Theta, .Epsilon, .Mu, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omicron, .Nu],
    [.Tau, .Iota, .Mu, .Omicron, .Theta, .Epsilon, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Alpha, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Sigma, .Epsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Epsilon, .Upsilon, .Eta],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Lambda, .Eta, .Nu],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v0_17_pair : verseCount .Greek v0_17 = 115 ∧ verseTotal .Greek v0_17 = 10770 := ⟨rfl, rfl⟩

/-- 1 Timothy 1:19 (Pym 69, 6947). -/
def v0_18 : VerseOf .Greek := [
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Alpha, .Theta, .Eta, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Delta, .Eta, .Sigma, .Iota, .Nu],
    [.Eta, .Nu],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omega, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu, .Alpha, .Upsilon, .Alpha, .Gamma, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_18_pair : verseCount .Greek v0_18 = 69 ∧ verseTotal .Greek v0_18 = 6947 := ⟨rfl, rfl⟩

/-- 1 Timothy 1:20 (Pym 72, 8551). -/
def v0_19 : VerseOf .Greek := [
    [.Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Nu, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Epsilon, .Xi, .Alpha, .Nu, .Delta, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Alpha],
    [.Tau, .Omega],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Alpha, .Iota, .Delta, .Epsilon, .Upsilon, .Theta, .Omega, .Sigma, .Iota],
    [.Mu, .Eta],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Epsilon, .Iota, .Nu]
  ]
theorem v0_19_pair : verseCount .Greek v0_19 = 72 ∧ verseTotal .Greek v0_19 = 8551 := ⟨rfl, rfl⟩

/-- 1 Timothy 2:1 (Pym 86, 13335). -/
def v0_20 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omega],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Delta, .Epsilon, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Epsilon, .Upsilon, .Xi, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu]
  ]
theorem v0_20_pair : verseCount .Greek v0_20 = 86 ∧ verseTotal .Greek v0_20 = 13335 := ⟨rfl, rfl⟩

/-- 1 Timothy 2:2 (Pym 95, 11467). -/
def v0_21 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Omicron, .Chi, .Eta],
    [.Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Eta, .Rho, .Epsilon, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Sigma, .Upsilon, .Chi, .Iota, .Omicron, .Nu],
    [.Beta, .Iota, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha, .Gamma, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Epsilon, .Upsilon, .Sigma, .Epsilon, .Beta, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Epsilon, .Mu, .Nu, .Omicron, .Tau, .Eta, .Tau, .Iota]
  ]
theorem v0_21_pair : verseCount .Greek v0_21 = 95 ∧ verseTotal .Greek v0_21 = 11467 := ⟨rfl, rfl⟩

/-- 1 Timothy 2:3 (Pym 47, 6837). -/
def v0_22 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Delta, .Epsilon, .Kappa, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_22_pair : verseCount .Greek v0_22 = 47 ∧ verseTotal .Greek v0_22 = 6837 := ⟨rfl, rfl⟩

/-- 1 Timothy 2:4 (Pym 58, 5576). -/
def v0_23 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Sigma, .Omega, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu]
  ]
theorem v0_23_pair : verseCount .Greek v0_23 = 58 ∧ verseTotal .Greek v0_23 = 5576 := ⟨rfl, rfl⟩

/-- 1 Timothy 2:5 (Pym 59, 7695). -/
def v0_24 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Sigma, .Iota, .Tau, .Eta, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_24_pair : verseCount .Greek v0_24 = 59 ∧ verseTotal .Greek v0_24 = 7695 := ⟨rfl, rfl⟩

/-- 1 Timothy 2:6 (Pym 55, 6903). -/
def v0_25 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Tau, .Iota, .Lambda, .Upsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Delta, .Iota, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_25_pair : verseCount .Greek v0_25 = 55 ∧ verseTotal .Greek v0_25 = 6903 := ⟨rfl, rfl⟩

/-- 1 Timothy 2:7 (Pym 85, 7971). -/
def v0_26 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Tau, .Epsilon, .Theta, .Eta, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Kappa, .Eta, .Rho, .Upsilon, .Xi],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Omicron, .Upsilon],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Mu, .Alpha, .Iota],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha]
  ]
theorem v0_26_pair : verseCount .Greek v0_26 = 85 ∧ verseTotal .Greek v0_26 = 7971 := ⟨rfl, rfl⟩

/-- 1 Timothy 2:8 (Pym 90, 11538). -/
def v0_27 : VerseOf .Greek := [
    [.Beta, .Omicron, .Upsilon, .Lambda, .Omicron, .Mu, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omicron, .Pi, .Omega],
    [.Epsilon, .Pi, .Alpha, .Iota, .Rho, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Omicron, .Sigma, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Omicron, .Rho, .Gamma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha, .Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_27_pair : verseCount .Greek v0_27 = 90 ∧ verseTotal .Greek v0_27 = 11538 := ⟨rfl, rfl⟩

/-- 1 Timothy 2:9 (Pym 123, 16210). -/
def v0_28 : VerseOf .Greek := [
    [.Omega, .Sigma, .Alpha, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Tau, .Omicron, .Lambda, .Eta],
    [.Kappa, .Omicron, .Sigma, .Mu, .Iota, .Omega],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Alpha, .Iota, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omega, .Phi, .Rho, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Omicron, .Sigma, .Mu, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Alpha, .SigmaFinal],
    [.Mu, .Eta],
    [.Epsilon, .Nu],
    [.Pi, .Lambda, .Epsilon, .Gamma, .Mu, .Alpha, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Rho, .Upsilon, .Sigma, .Iota, .Omega],
    [.Eta],
    [.Mu, .Alpha, .Rho, .Gamma, .Alpha, .Rho, .Iota, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Sigma, .Mu, .Omega],
    [.Pi, .Omicron, .Lambda, .Upsilon, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota]
  ]
theorem v0_28_pair : verseCount .Greek v0_28 = 123 ∧ verseTotal .Greek v0_28 = 16210 := ⟨rfl, rfl⟩

/-- 1 Timothy 2:10 (Pym 56, 3721). -/
def v0_29 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Omicron],
    [.Pi, .Rho, .Epsilon, .Pi, .Epsilon, .Iota],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Xi, .Iota, .Nu],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Alpha, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Sigma, .Epsilon, .Beta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Delta, .Iota],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omega, .Nu]
  ]
theorem v0_29_pair : verseCount .Greek v0_29 = 56 ∧ verseTotal .Greek v0_29 = 3721 := ⟨rfl, rfl⟩

/-- 1 Timothy 2:11 (Pym 34, 4197). -/
def v0_30 : VerseOf .Greek := [
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Epsilon, .Nu],
    [.Eta, .Sigma, .Upsilon, .Chi, .Iota, .Alpha],
    [.Mu, .Alpha, .Nu, .Theta, .Alpha, .Nu, .Epsilon, .Tau, .Omega],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Gamma, .Eta]
  ]
theorem v0_30_pair : verseCount .Greek v0_30 = 34 ∧ verseTotal .Greek v0_30 = 4197 := ⟨rfl, rfl⟩

/-- 1 Timothy 2:12 (Pym 64, 5822). -/
def v0_31 : VerseOf .Greek := [
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Iota, .Nu],
    [.Delta, .Epsilon],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Iota, .Tau, .Rho, .Epsilon, .Pi, .Omega],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Alpha, .Upsilon, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .Iota, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Eta, .Sigma, .Upsilon, .Chi, .Iota, .Alpha]
  ]
theorem v0_31_pair : verseCount .Greek v0_31 = 64 ∧ verseTotal .Greek v0_31 = 5822 := ⟨rfl, rfl⟩

/-- 1 Timothy 2:13 (Pym 27, 2755). -/
def v0_32 : VerseOf .Greek := [
    [.Alpha, .Delta, .Alpha, .Mu],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Lambda, .Alpha, .Sigma, .Theta, .Eta],
    [.Epsilon, .Iota, .Tau, .Alpha],
    [.Epsilon, .Upsilon, .Alpha]
  ]
theorem v0_32_pair : verseCount .Greek v0_32 = 27 ∧ verseTotal .Greek v0_32 = 2755 := ⟨rfl, rfl⟩

/-- 1 Timothy 2:14 (Pym 54, 2780). -/
def v0_33 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Delta, .Alpha, .Mu],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Pi, .Alpha, .Tau, .Eta, .Theta, .Eta],
    [.Eta],
    [.Delta, .Epsilon],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Epsilon, .Xi, .Alpha, .Pi, .Alpha, .Tau, .Eta, .Theta, .Epsilon, .Iota, .Sigma, .Alpha],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu]
  ]
theorem v0_33_pair : verseCount .Greek v0_33 = 54 ∧ verseTotal .Greek v0_33 = 2780 := ⟨rfl, rfl⟩

/-- 1 Timothy 2:15 (Pym 79, 8809). -/
def v0_34 : VerseOf .Greek := [
    [.Sigma, .Omega, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omicron, .Gamma, .Omicron, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Epsilon, .Iota, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Iota, .Alpha, .Sigma, .Mu, .Omega],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Sigma, .Omega, .Phi, .Rho, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal]
  ]
theorem v0_34_pair : verseCount .Greek v0_34 = 79 ∧ verseTotal .Greek v0_34 = 8809 := ⟨rfl, rfl⟩

/-- 1 Timothy 3:1 (Pym 52, 4653). -/
def v0_35 : VerseOf .Greek := [
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Sigma, .Kappa, .Omicron, .Pi, .Eta, .SigmaFinal],
    [.Omicron, .Rho, .Epsilon, .Gamma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Epsilon, .Iota]
  ]
theorem v0_35_pair : verseCount .Greek v0_35 = 52 ∧ verseTotal .Greek v0_35 = 4653 := ⟨rfl, rfl⟩

/-- 1 Timothy 3:2 (Pym 93, 7739). -/
def v0_36 : VerseOf .Greek := [
    [.Delta, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Kappa, .Omicron, .Pi, .Omicron, .Nu],
    [.Alpha, .Nu, .Epsilon, .Pi, .Iota, .Lambda, .Eta, .Mu, .Pi, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Mu, .Iota, .Alpha, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha],
    [.Nu, .Eta, .Phi, .Alpha, .Lambda, .Iota, .Omicron, .Nu],
    [.Sigma, .Omega, .Phi, .Rho, .Omicron, .Nu, .Alpha],
    [.Kappa, .Omicron, .Sigma, .Mu, .Iota, .Omicron, .Nu],
    [.Phi, .Iota, .Lambda, .Omicron, .Xi, .Epsilon, .Nu, .Omicron, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Kappa, .Tau, .Iota, .Kappa, .Omicron, .Nu]
  ]
theorem v0_36_pair : verseCount .Greek v0_36 = 93 ∧ verseTotal .Greek v0_36 = 7739 := ⟨rfl, rfl⟩

/-- 1 Timothy 3:3 (Pym 47, 3250). -/
def v0_37 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Pi, .Alpha, .Rho, .Omicron, .Iota, .Nu, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Pi, .Lambda, .Eta, .Kappa, .Tau, .Eta, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Pi, .Iota, .Epsilon, .Iota, .Kappa, .Eta],
    [.Alpha, .Mu, .Alpha, .Chi, .Omicron, .Nu],
    [.Alpha, .Phi, .Iota, .Lambda, .Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Omicron, .Nu]
  ]
theorem v0_37_pair : verseCount .Greek v0_37 = 47 ∧ verseTotal .Greek v0_37 = 3250 := ⟨rfl, rfl⟩

/-- 1 Timothy 3:4 (Pym 69, 8258). -/
def v0_38 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Delta, .Iota, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Iota, .Sigma, .Tau, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Gamma, .Eta],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Sigma, .Epsilon, .Mu, .Nu, .Omicron, .Tau, .Eta, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_38_pair : verseCount .Greek v0_38 = 69 ∧ verseTotal .Greek v0_38 = 8258 := ⟨rfl, rfl⟩

/-- 1 Timothy 3:5 (Pym 65, 6568). -/
def v0_39 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Delta, .Iota, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Tau, .Eta, .Nu, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Epsilon, .Nu],
    [.Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Mu, .Epsilon, .Lambda, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_39_pair : verseCount .Greek v0_39 = 65 ∧ verseTotal .Greek v0_39 = 6568 := ⟨rfl, rfl⟩

/-- 1 Timothy 3:6 (Pym 48, 5907). -/
def v0_40 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Nu, .Epsilon, .Omicron, .Phi, .Upsilon, .Tau, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Tau, .Upsilon, .Phi, .Omega, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Mu, .Alpha],
    [.Epsilon, .Mu, .Pi, .Epsilon, .Sigma, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .Upsilon]
  ]
theorem v0_40_pair : verseCount .Greek v0_40 = 48 ∧ verseTotal .Greek v0_40 = 5907 := ⟨rfl, rfl⟩

/-- 1 Timothy 3:7 (Pym 83, 6728). -/
def v0_41 : VerseOf .Greek := [
    [.Delta, .Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Lambda, .Eta, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Xi, .Omega, .Theta, .Epsilon, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Nu, .Epsilon, .Iota, .Delta, .Iota, .Sigma, .Mu, .Omicron, .Nu],
    [.Epsilon, .Mu, .Pi, .Epsilon, .Sigma, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Gamma, .Iota, .Delta, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .Upsilon]
  ]
theorem v0_41_pair : verseCount .Greek v0_41 = 83 ∧ verseTotal .Greek v0_41 = 6728 := ⟨rfl, rfl⟩

/-- 1 Timothy 3:8 (Pym 70, 10363). -/
def v0_42 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Omega, .Sigma, .Alpha, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Sigma, .Epsilon, .Mu, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Delta, .Iota, .Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Omicron, .Iota, .Nu, .Omega],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Mu, .Eta],
    [.Alpha, .Iota, .Sigma, .Chi, .Rho, .Omicron, .Kappa, .Epsilon, .Rho, .Delta, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_42_pair : verseCount .Greek v0_42 = 70 ∧ verseTotal .Greek v0_42 = 10363 := ⟨rfl, rfl⟩

/-- 1 Timothy 3:9 (Pym 46, 5956). -/
def v0_43 : VerseOf .Greek := [
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Upsilon, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Alpha],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Delta, .Eta, .Sigma, .Epsilon, .Iota]
  ]
theorem v0_43_pair : verseCount .Greek v0_43 = 46 ∧ verseTotal .Greek v0_43 = 5956 := ⟨rfl, rfl⟩

/-- 1 Timothy 3:10 (Pym 62, 6666). -/
def v0_44 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Alpha, .Zeta, .Epsilon, .Sigma, .Theta, .Omega, .Sigma, .Alpha, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Tau, .Alpha],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Epsilon, .Iota, .Tau, .Omega, .Sigma, .Alpha, .Nu],
    [.Alpha, .Nu, .Epsilon, .Gamma, .Kappa, .Lambda, .Eta, .Tau, .Omicron, .Iota],
    [.Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_44_pair : verseCount .Greek v0_44 = 62 ∧ verseTotal .Greek v0_44 = 6666 := ⟨rfl, rfl⟩

/-- 1 Timothy 3:11 (Pym 54, 7173). -/
def v0_45 : VerseOf .Greek := [
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha, .SigmaFinal],
    [.Omega, .Sigma, .Alpha, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Sigma, .Epsilon, .Mu, .Nu, .Alpha, .SigmaFinal],
    [.Mu, .Eta],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Nu, .Eta, .Phi, .Alpha, .Lambda, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu]
  ]
theorem v0_45_pair : verseCount .Greek v0_45 = 54 ∧ verseTotal .Greek v0_45 = 7173 := ⟨rfl, rfl⟩

/-- 1 Timothy 3:12 (Pym 72, 9373). -/
def v0_46 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Omega, .Sigma, .Alpha, .Nu],
    [.Mu, .Iota, .Alpha, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Iota, .Sigma, .Tau, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Iota, .Delta, .Iota, .Omega, .Nu],
    [.Omicron, .Iota, .Kappa, .Omega, .Nu]
  ]
theorem v0_46_pair : verseCount .Greek v0_46 = 72 ∧ verseTotal .Greek v0_46 = 9373 := ⟨rfl, rfl⟩

/-- 1 Timothy 3:13 (Pym 95, 9239). -/
def v0_47 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Beta, .Alpha, .Theta, .Mu, .Omicron, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Tau, .Eta],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_47_pair : verseCount .Greek v0_47 = 95 ∧ verseTotal .Greek v0_47 = 9239 := ⟨rfl, rfl⟩

/-- 1 Timothy 3:14 (Pym 39, 5403). -/
def v0_48 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Sigma, .Omicron, .Iota],
    [.Gamma, .Rho, .Alpha, .Phi, .Omega],
    [.Epsilon, .Lambda, .Pi, .Iota, .Zeta, .Omega, .Nu],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Chi, .Epsilon, .Iota]
  ]
theorem v0_48_pair : verseCount .Greek v0_48 = 39 ∧ verseTotal .Greek v0_48 = 5403 := ⟨rfl, rfl⟩

/-- 1 Timothy 3:15 (Pym 104, 11882). -/
def v0_49 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Beta, .Rho, .Alpha, .Delta, .Upsilon, .Nu, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Iota, .Delta, .Eta, .SigmaFinal],
    [.Pi, .Omega, .SigmaFinal],
    [.Delta, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Omicron, .Iota, .Kappa, .Omega],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Rho, .Epsilon, .Phi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Zeta, .Omega, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Tau, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Rho, .Alpha, .Iota, .Omega, .Mu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_49_pair : verseCount .Greek v0_49 = 104 ∧ verseTotal .Greek v0_49 = 11882 := ⟨rfl, rfl⟩

/-- 1 Timothy 3:16 (Pym 145, 15542). -/
def v0_50 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omega, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Upsilon, .Sigma, .Epsilon, .Beta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Mu, .Upsilon, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Epsilon, .Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Omega, .Phi, .Theta, .Eta],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Eta, .Rho, .Upsilon, .Chi, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega],
    [.Alpha, .Nu, .Epsilon, .Lambda, .Eta, .Mu, .Phi, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Delta, .Omicron, .Xi, .Eta]
  ]
theorem v0_50_pair : verseCount .Greek v0_50 = 145 ∧ verseTotal .Greek v0_50 = 15542 := ⟨rfl, rfl⟩

/-- 1 Timothy 4:1 (Pym 117, 12969). -/
def v0_51 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Rho, .Eta, .Tau, .Omega, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Sigma, .Iota],
    [.Pi, .Lambda, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omega, .Nu]
  ]
theorem v0_51_pair : verseCount .Greek v0_51 = 117 ∧ verseTotal .Greek v0_51 = 12969 := ⟨rfl, rfl⟩

/-- 1 Timothy 4:2 (Pym 56, 6662). -/
def v0_52 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Upsilon, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Iota],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Lambda, .Omicron, .Gamma, .Omega, .Nu],
    [.Kappa, .Epsilon, .Kappa, .Alpha, .Upsilon, .Sigma, .Tau, .Eta, .Rho, .Iota, .Alpha, .Sigma, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Iota, .Delta, .Iota, .Alpha, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Delta, .Eta, .Sigma, .Iota, .Nu]
  ]
theorem v0_52_pair : verseCount .Greek v0_52 = 56 ∧ verseTotal .Greek v0_52 = 6662 := ⟨rfl, rfl⟩

/-- 1 Timothy 4:3 (Pym 108, 13346). -/
def v0_53 : VerseOf .Greek := [
    [.Kappa, .Omega, .Lambda, .Upsilon, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Gamma, .Alpha, .Mu, .Epsilon, .Iota, .Nu],
    [.Alpha, .Pi, .Epsilon, .Chi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Beta, .Rho, .Omega, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Alpha],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Tau, .Iota, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha, .Lambda, .Eta, .Mu, .Psi, .Iota, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Gamma, .Nu, .Omega, .Kappa, .Omicron, .Sigma, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v0_53_pair : verseCount .Greek v0_53 = 108 ∧ verseTotal .Greek v0_53 = 13346 := ⟨rfl, rfl⟩

/-- 1 Timothy 4:4 (Pym 65, 5490). -/
def v0_54 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Kappa, .Tau, .Iota, .Sigma, .Mu, .Alpha],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron, .Beta, .Lambda, .Eta, .Tau, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu]
  ]
theorem v0_54_pair : verseCount .Greek v0_54 = 65 ∧ verseTotal .Greek v0_54 = 5490 := ⟨rfl, rfl⟩

/-- 1 Timothy 4:5 (Pym 36, 3370). -/
def v0_55 : VerseOf .Greek := [
    [.Alpha, .Gamma, .Iota, .Alpha, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Iota, .Alpha],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Tau, .Epsilon, .Upsilon, .Xi, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_55_pair : verseCount .Greek v0_55 = 36 ∧ verseTotal .Greek v0_55 = 3370 := ⟨rfl, rfl⟩

/-- 1 Timothy 4:6 (Pym 126, 13733). -/
def v0_56 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Upsilon, .Pi, .Omicron, .Tau, .Iota, .Theta, .Epsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Eta],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Tau, .Rho, .Epsilon, .Phi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Eta],
    [.Pi, .Alpha, .Rho, .Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Kappa, .Alpha, .SigmaFinal]
  ]
theorem v0_56_pair : verseCount .Greek v0_56 = 126 ∧ verseTotal .Greek v0_56 = 13733 := ⟨rfl, rfl⟩

/-- 1 Timothy 4:7 (Pym 68, 7600). -/
def v0_57 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Beta, .Epsilon, .Beta, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Rho, .Alpha, .Omega, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Upsilon, .Theta, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Iota, .Tau, .Omicron, .Upsilon],
    [.Gamma, .Upsilon, .Mu, .Nu, .Alpha, .Zeta, .Epsilon],
    [.Delta, .Epsilon],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Upsilon, .Sigma, .Epsilon, .Beta, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v0_57_pair : verseCount .Greek v0_57 = 68 ∧ verseTotal .Greek v0_57 = 7600 := ⟨rfl, rfl⟩

/-- 1 Timothy 4:8 (Pym 117, 13855). -/
def v0_58 : VerseOf .Greek := [
    [.Eta],
    [.Gamma, .Alpha, .Rho],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Iota, .Kappa, .Eta],
    [.Gamma, .Upsilon, .Mu, .Nu, .Alpha, .Sigma, .Iota, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omega, .Phi, .Epsilon, .Lambda, .Iota, .Mu, .Omicron, .SigmaFinal],
    [.Eta],
    [.Delta, .Epsilon],
    [.Epsilon, .Upsilon, .Sigma, .Epsilon, .Beta, .Epsilon, .Iota, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Omega, .Phi, .Epsilon, .Lambda, .Iota, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Nu, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal]
  ]
theorem v0_58_pair : verseCount .Greek v0_58 = 117 ∧ verseTotal .Greek v0_58 = 13855 := ⟨rfl, rfl⟩

/-- 1 Timothy 4:9 (Pym 33, 3197). -/
def v0_59 : VerseOf .Greek := [
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Delta, .Omicron, .Chi, .Eta, .SigmaFinal],
    [.Alpha, .Xi, .Iota, .Omicron, .SigmaFinal]
  ]
theorem v0_59_pair : verseCount .Greek v0_59 = 33 ∧ verseTotal .Greek v0_59 = 3197 := ⟨rfl, rfl⟩

/-- 1 Timothy 4:10 (Pym 96, 12982). -/
def v0_60 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Omicron, .Pi, .Iota, .Omega, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Nu, .Epsilon, .Iota, .Delta, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Lambda, .Pi, .Iota, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Theta, .Epsilon, .Omega],
    [.Zeta, .Omega, .Nu, .Tau, .Iota],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Sigma, .Omega, .Tau, .Eta, .Rho],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Mu, .Alpha, .Lambda, .Iota, .Sigma, .Tau, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Omega, .Nu]
  ]
theorem v0_60_pair : verseCount .Greek v0_60 = 96 ∧ verseTotal .Greek v0_60 = 12982 := ⟨rfl, rfl⟩

/-- 1 Timothy 4:11 (Pym 25, 1535). -/
def v0_61 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Epsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon]
  ]
theorem v0_61_pair : verseCount .Greek v0_61 = 25 ∧ verseTotal .Greek v0_61 = 1535 := ⟨rfl, rfl⟩

/-- 1 Timothy 4:12 (Pym 95, 12016). -/
def v0_62 : VerseOf .Greek := [
    [.Mu, .Eta, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Nu, .Epsilon, .Omicron, .Tau, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Phi, .Rho, .Omicron, .Nu, .Epsilon, .Iota, .Tau, .Omega],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Upsilon, .Pi, .Omicron, .SigmaFinal],
    [.Gamma, .Iota, .Nu, .Omicron, .Upsilon],
    [.Tau, .Omega, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Epsilon, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Rho, .Omicron, .Phi, .Eta],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Epsilon, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Nu, .Epsilon, .Iota, .Alpha]
  ]
theorem v0_62_pair : verseCount .Greek v0_62 = 95 ∧ verseTotal .Greek v0_62 = 12016 := ⟨rfl, rfl⟩

/-- 1 Timothy 4:13 (Pym 52, 5671). -/
def v0_63 : VerseOf .Greek := [
    [.Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Chi, .Epsilon],
    [.Tau, .Eta],
    [.Alpha, .Nu, .Alpha, .Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Iota],
    [.Tau, .Eta],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Sigma, .Epsilon, .Iota],
    [.Tau, .Eta],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Iota, .Alpha]
  ]
theorem v0_63_pair : verseCount .Greek v0_63 = 52 ∧ verseTotal .Greek v0_63 = 5671 := ⟨rfl, rfl⟩

/-- 1 Timothy 4:14 (Pym 85, 11318). -/
def v0_64 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Alpha, .Mu, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Chi, .Alpha, .Rho, .Iota, .Sigma, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Sigma, .Omicron, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Epsilon, .Pi, .Iota, .Theta, .Epsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_64_pair : verseCount .Greek v0_64 = 85 ∧ verseTotal .Greek v0_64 = 11318 := ⟨rfl, rfl⟩

/-- 1 Timothy 4:15 (Pym 50, 5190). -/
def v0_65 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Mu, .Epsilon, .Lambda, .Epsilon, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Sigma, .Theta, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Eta],
    [.Pi, .Rho, .Omicron, .Kappa, .Omicron, .Pi, .Eta],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Alpha],
    [.Eta],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu]
  ]
theorem v0_65_pair : verseCount .Greek v0_65 = 50 ∧ verseTotal .Greek v0_65 = 5190 := ⟨rfl, rfl⟩

/-- 1 Timothy 4:16 (Pym 87, 11706). -/
def v0_66 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Chi, .Epsilon],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Iota, .Alpha],
    [.Epsilon, .Pi, .Iota, .Mu, .Epsilon, .Nu, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Omicron, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Sigma, .Omega, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_66_pair : verseCount .Greek v0_66 = 87 ∧ verseTotal .Greek v0_66 = 11706 := ⟨rfl, rfl⟩

/-- 1 Timothy 5:1 (Pym 61, 8458). -/
def v0_67 : VerseOf .Greek := [
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omega],
    [.Mu, .Eta],
    [.Epsilon, .Pi, .Iota, .Pi, .Lambda, .Eta, .Xi, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Omega, .SigmaFinal],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Nu, .Epsilon, .Omega, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_67_pair : verseCount .Greek v0_67 = 61 ∧ verseTotal .Greek v0_67 = 8458 := ⟨rfl, rfl⟩

/-- 1 Timothy 5:2 (Pym 49, 6663). -/
def v0_68 : VerseOf .Greek := [
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Nu, .Epsilon, .Omega, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Alpha, .Gamma, .Nu, .Epsilon, .Iota, .Alpha]
  ]
theorem v0_68_pair : verseCount .Greek v0_68 = 49 ∧ verseTotal .Greek v0_68 = 6663 := ⟨rfl, rfl⟩

/-- 1 Timothy 5:3 (Pym 22, 4090). -/
def v0_69 : VerseOf .Greek := [
    [.Chi, .Eta, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Iota, .Mu, .Alpha],
    [.Tau, .Alpha, .SigmaFinal],
    [.Omicron, .Nu, .Tau, .Omega, .SigmaFinal],
    [.Chi, .Eta, .Rho, .Alpha, .SigmaFinal]
  ]
theorem v0_69_pair : verseCount .Greek v0_69 = 22 ∧ verseTotal .Greek v0_69 = 4090 := ⟨rfl, rfl⟩

/-- 1 Timothy 5:4 (Pym 135, 13380). -/
def v0_70 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Chi, .Eta, .Rho, .Alpha],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Eta],
    [.Epsilon, .Kappa, .Gamma, .Omicron, .Nu, .Alpha],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Mu, .Alpha, .Nu, .Theta, .Alpha, .Nu, .Epsilon, .Tau, .Omega, .Sigma, .Alpha, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Sigma, .Epsilon, .Beta, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Mu, .Omicron, .Iota, .Beta, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Delta, .Iota, .Delta, .Omicron, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Gamma, .Omicron, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron, .Delta, .Epsilon, .Kappa, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_70_pair : verseCount .Greek v0_70 = 135 ∧ verseTotal .Greek v0_70 = 13380 := ⟨rfl, rfl⟩

/-- 1 Timothy 5:5 (Pym 95, 8934). -/
def v0_71 : VerseOf .Greek := [
    [.Eta],
    [.Delta, .Epsilon],
    [.Omicron, .Nu, .Tau, .Omega, .SigmaFinal],
    [.Chi, .Eta, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Mu, .Omicron, .Nu, .Omega, .Mu, .Epsilon, .Nu, .Eta],
    [.Eta, .Lambda, .Pi, .Iota, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Mu, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Delta, .Epsilon, .Eta, .Sigma, .Epsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Alpha, .Iota, .SigmaFinal],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal]
  ]
theorem v0_71_pair : verseCount .Greek v0_71 = 95 ∧ verseTotal .Greek v0_71 = 8934 := ⟨rfl, rfl⟩

/-- 1 Timothy 5:6 (Pym 24, 3085). -/
def v0_72 : VerseOf .Greek := [
    [.Eta],
    [.Delta, .Epsilon],
    [.Sigma, .Pi, .Alpha, .Tau, .Alpha, .Lambda, .Omega, .Sigma, .Alpha],
    [.Zeta, .Omega, .Sigma, .Alpha],
    [.Tau, .Epsilon, .Theta, .Nu, .Eta, .Kappa, .Epsilon, .Nu]
  ]
theorem v0_72_pair : verseCount .Greek v0_72 = 24 ∧ verseTotal .Greek v0_72 = 3085 := ⟨rfl, rfl⟩

/-- 1 Timothy 5:7 (Pym 37, 3096). -/
def v0_73 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Nu, .Epsilon, .Pi, .Iota, .Lambda, .Eta, .Mu, .Pi, .Tau, .Omicron, .Iota],
    [.Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_73_pair : verseCount .Greek v0_73 = 37 ∧ verseTotal .Greek v0_73 = 3096 := ⟨rfl, rfl⟩

/-- 1 Timothy 5:8 (Pym 78, 9698). -/
def v0_74 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Iota, .Delta, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Lambda, .Iota, .Sigma, .Tau, .Alpha],
    [.Omicron, .Iota, .Kappa, .Epsilon, .Iota, .Omega, .Nu],
    [.Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Nu, .Omicron, .Epsilon, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Eta, .Rho, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Chi, .Epsilon, .Iota, .Rho, .Omega, .Nu]
  ]
theorem v0_74_pair : verseCount .Greek v0_74 = 78 ∧ verseTotal .Greek v0_74 = 9698 := ⟨rfl, rfl⟩

/-- 1 Timothy 5:9 (Pym 58, 6309). -/
def v0_75 : VerseOf .Greek := [
    [.Chi, .Eta, .Rho, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Epsilon, .Gamma, .Epsilon, .Sigma, .Theta, .Omega],
    [.Mu, .Eta],
    [.Epsilon, .Lambda, .Alpha, .Tau, .Tau, .Omicron, .Nu],
    [.Epsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Xi, .Eta, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Upsilon, .Iota, .Alpha],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Omicron, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Eta]
  ]
theorem v0_75_pair : verseCount .Greek v0_75 = 58 ∧ verseTotal .Greek v0_75 = 6309 := ⟨rfl, rfl⟩

/-- 1 Timothy 5:10 (Pym 125, 11299). -/
def v0_76 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta],
    [.Epsilon, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Kappa, .Nu, .Omicron, .Tau, .Rho, .Omicron, .Phi, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Nu, .Omicron, .Delta, .Omicron, .Chi, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Iota, .Psi, .Epsilon, .Nu],
    [.Epsilon, .Iota],
    [.Theta, .Lambda, .Iota, .Beta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Eta, .Rho, .Kappa, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Epsilon, .Rho, .Gamma, .Omega],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omega],
    [.Epsilon, .Pi, .Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Epsilon, .Nu]
  ]
theorem v0_76_pair : verseCount .Greek v0_76 = 125 ∧ verseTotal .Greek v0_76 = 11299 := ⟨rfl, rfl⟩

/-- 1 Timothy 5:11 (Pym 70, 9450). -/
def v0_77 : VerseOf .Greek := [
    [.Nu, .Epsilon, .Omega, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Chi, .Eta, .Rho, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Iota, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Tau, .Rho, .Eta, .Nu, .Iota, .Alpha, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Gamma, .Alpha, .Mu, .Epsilon, .Iota, .Nu],
    [.Theta, .Epsilon, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_77_pair : verseCount .Greek v0_77 = 70 ∧ verseTotal .Greek v0_77 = 9450 := ⟨rfl, rfl⟩

/-- 1 Timothy 5:12 (Pym 38, 4764). -/
def v0_78 : VerseOf .Greek := [
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Kappa, .Rho, .Iota, .Mu, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Eta, .Theta, .Epsilon, .Tau, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_78_pair : verseCount .Greek v0_78 = 38 ∧ verseTotal .Greek v0_78 = 4764 := ⟨rfl, rfl⟩

/-- 1 Timothy 5:13 (Pym 104, 6979). -/
def v0_79 : VerseOf .Greek := [
    [.Alpha, .Mu, .Alpha],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Gamma, .Alpha, .Iota],
    [.Mu, .Alpha, .Nu, .Theta, .Alpha, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Rho, .Gamma, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Lambda, .Upsilon, .Alpha, .Rho, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Rho, .Gamma, .Omicron, .Iota],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Mu, .Eta],
    [.Delta, .Epsilon, .Omicron, .Nu, .Tau, .Alpha]
  ]
theorem v0_79_pair : verseCount .Greek v0_79 = 104 ∧ verseTotal .Greek v0_79 = 6979 := ⟨rfl, rfl⟩

/-- 1 Timothy 5:14 (Pym 98, 8963). -/
def v0_80 : VerseOf .Greek := [
    [.Beta, .Omicron, .Upsilon, .Lambda, .Omicron, .Mu, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Nu, .Epsilon, .Omega, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Gamma, .Alpha, .Mu, .Epsilon, .Iota, .Nu],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omicron, .Gamma, .Omicron, .Nu, .Epsilon, .Iota, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Epsilon, .Sigma, .Pi, .Omicron, .Tau, .Epsilon, .Iota, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon, .Mu, .Iota, .Alpha, .Nu],
    [.Alpha, .Phi, .Omicron, .Rho, .Mu, .Eta, .Nu],
    [.Delta, .Iota, .Delta, .Omicron, .Nu, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Alpha, .Nu, .Tau, .Iota, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omega],
    [.Lambda, .Omicron, .Iota, .Delta, .Omicron, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Nu]
  ]
theorem v0_80_pair : verseCount .Greek v0_80 = 98 ∧ verseTotal .Greek v0_80 = 8963 := ⟨rfl, rfl⟩

/-- 1 Timothy 5:15 (Pym 36, 3982). -/
def v0_81 : VerseOf .Greek := [
    [.Eta, .Delta, .Eta],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Tau, .Rho, .Alpha, .Pi, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha]
  ]
theorem v0_81_pair : verseCount .Greek v0_81 = 36 ∧ verseTotal .Greek v0_81 = 3982 := ⟨rfl, rfl⟩

/-- 1 Timothy 5:16 (Pym 82, 9723). -/
def v0_82 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Eta],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Chi, .Eta, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Rho, .Kappa, .Epsilon, .Iota, .Tau, .Omega],
    [.Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Beta, .Alpha, .Rho, .Epsilon, .Iota, .Sigma, .Theta, .Omega],
    [.Eta],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Omicron, .Nu, .Tau, .Omega, .SigmaFinal],
    [.Chi, .Eta, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Rho, .Kappa, .Epsilon, .Sigma, .Eta]
  ]
theorem v0_82_pair : verseCount .Greek v0_82 = 82 ∧ verseTotal .Greek v0_82 = 9723 := ⟨rfl, rfl⟩

/-- 1 Timothy 5:17 (Pym 87, 10621). -/
def v0_83 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Epsilon, .Sigma, .Tau, .Omega, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Delta, .Iota, .Pi, .Lambda, .Eta, .SigmaFinal],
    [.Tau, .Iota, .Mu, .Eta, .SigmaFinal],
    [.Alpha, .Xi, .Iota, .Omicron, .Upsilon, .Sigma, .Theta, .Omega, .Sigma, .Alpha, .Nu],
    [.Mu, .Alpha, .Lambda, .Iota, .Sigma, .Tau, .Alpha],
    [.Omicron, .Iota],
    [.Kappa, .Omicron, .Pi, .Iota, .Omega, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Iota, .Alpha]
  ]
theorem v0_83_pair : verseCount .Greek v0_83 = 87 ∧ verseTotal .Greek v0_83 = 10621 := ⟨rfl, rfl⟩

/-- 1 Timothy 5:18 (Pym 65, 8515). -/
def v0_84 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Eta],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Beta, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Lambda, .Omicron, .Omega, .Nu, .Tau, .Alpha],
    [.Omicron, .Upsilon],
    [.Phi, .Iota, .Mu, .Omega, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Xi, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Tau, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Iota, .Sigma, .Theta, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_84_pair : verseCount .Greek v0_84 = 65 ∧ verseTotal .Greek v0_84 = 8515 := ⟨rfl, rfl⟩

/-- 1 Timothy 5:19 (Pym 65, 8142). -/
def v0_85 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Rho, .Iota, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Epsilon, .Chi, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Pi, .Iota],
    [.Delta, .Upsilon, .Omicron],
    [.Eta],
    [.Tau, .Rho, .Iota, .Omega, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omega, .Nu]
  ]
theorem v0_85_pair : verseCount .Greek v0_85 = 65 ∧ verseTotal .Greek v0_85 = 8142 := ⟨rfl, rfl⟩

/-- 1 Timothy 5:20 (Pym 60, 7877). -/
def v0_86 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Alpha, .Nu, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Chi, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Iota],
    [.Phi, .Omicron, .Beta, .Omicron, .Nu],
    [.Epsilon, .Chi, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_86_pair : verseCount .Greek v0_86 = 60 ∧ verseTotal .Greek v0_86 = 7877 := ⟨rfl, rfl⟩

/-- 1 Timothy 5:21 (Pym 118, 16270). -/
def v0_87 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Mu, .Alpha, .Iota],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Kappa, .Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Xi, .Eta, .SigmaFinal],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Kappa, .Rho, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Pi, .Omicron, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Lambda, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v0_87_pair : verseCount .Greek v0_87 = 118 ∧ verseTotal .Greek v0_87 = 16270 := ⟨rfl, rfl⟩

/-- 1 Timothy 5:22 (Pym 74, 7478). -/
def v0_88 : VerseOf .Greek := [
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Chi, .Epsilon, .Omega, .SigmaFinal],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Iota],
    [.Epsilon, .Pi, .Iota, .Tau, .Iota, .Theta, .Epsilon, .Iota],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Epsilon, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Tau, .Rho, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Nu, .Omicron, .Nu],
    [.Tau, .Eta, .Rho, .Epsilon, .Iota]
  ]
theorem v0_88_pair : verseCount .Greek v0_88 = 74 ∧ verseTotal .Greek v0_88 = 7478 := ⟨rfl, rfl⟩

/-- 1 Timothy 5:23 (Pym 69, 9027). -/
def v0_89 : VerseOf .Greek := [
    [.Mu, .Eta, .Kappa, .Epsilon, .Tau, .Iota],
    [.Upsilon, .Delta, .Rho, .Omicron, .Pi, .Omicron, .Tau, .Epsilon, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Omicron, .Iota, .Nu, .Omega],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omega],
    [.Chi, .Rho, .Omega],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Chi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Upsilon, .Kappa, .Nu, .Alpha, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_89_pair : verseCount .Greek v0_89 = 69 ∧ verseTotal .Greek v0_89 = 9027 := ⟨rfl, rfl⟩

/-- 1 Timothy 5:24 (Pym 79, 7786). -/
def v0_90 : VerseOf .Greek := [
    [.Tau, .Iota, .Nu, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Delta, .Eta, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .Alpha, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Sigma, .Iota, .Nu],
    [.Tau, .Iota, .Sigma, .Iota, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_90_pair : verseCount .Greek v0_90 = 79 ∧ verseTotal .Greek v0_90 = 7786 := ⟨rfl, rfl⟩

/-- 1 Timothy 5:25 (Pym 63, 8084). -/
def v0_91 : VerseOf .Greek := [
    [.Omega, .Sigma, .Alpha, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Tau, .Alpha],
    [.Kappa, .Alpha, .Lambda, .Alpha],
    [.Pi, .Rho, .Omicron, .Delta, .Eta, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Omega, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Kappa, .Rho, .Upsilon, .Beta, .Eta, .Nu, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_91_pair : verseCount .Greek v0_91 = 63 ∧ verseTotal .Greek v0_91 = 8084 := ⟨rfl, rfl⟩

/-- 1 Timothy 6:1 (Pym 111, 11271). -/
def v0_92 : VerseOf .Greek := [
    [.Omicron, .Sigma, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Zeta, .Upsilon, .Gamma, .Omicron, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Delta, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon, .Sigma, .Pi, .Omicron, .Tau, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Tau, .Iota, .Mu, .Eta, .SigmaFinal],
    [.Alpha, .Xi, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta, .Gamma, .Epsilon, .Iota, .Sigma, .Theta, .Omega, .Sigma, .Alpha, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Iota, .Alpha],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v0_92_pair : verseCount .Greek v0_92 = 111 ∧ verseTotal .Greek v0_92 = 11271 := ⟨rfl, rfl⟩

/-- 1 Timothy 6:2 (Pym 160, 15319). -/
def v0_93 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon, .Sigma, .Pi, .Omicron, .Tau, .Alpha, .SigmaFinal],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha, .Phi, .Rho, .Omicron, .Nu, .Epsilon, .Iota, .Tau, .Omega, .Sigma, .Alpha, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Epsilon, .Tau, .Omega, .Sigma, .Alpha, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Upsilon, .Epsilon, .Rho, .Gamma, .Epsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Iota, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota]
  ]
theorem v0_93_pair : verseCount .Greek v0_93 = 160 ∧ verseTotal .Greek v0_93 = 15319 := ⟨rfl, rfl⟩

/-- 1 Timothy 6:3 (Pym 108, 11612). -/
def v0_94 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Gamma, .Iota, .Alpha, .Iota, .Nu, .Omicron, .Upsilon, .Sigma, .Iota],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Upsilon, .Sigma, .Epsilon, .Beta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Iota, .Alpha]
  ]
theorem v0_94_pair : verseCount .Greek v0_94 = 108 ∧ verseTotal .Greek v0_94 = 11612 := ⟨rfl, rfl⟩

/-- 1 Timothy 6:4 (Pym 105, 11225). -/
def v0_95 : VerseOf .Greek := [
    [.Tau, .Epsilon, .Tau, .Upsilon, .Phi, .Omega, .Tau, .Alpha, .Iota],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Nu, .Omicron, .Sigma, .Omega, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Zeta, .Eta, .Tau, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Mu, .Alpha, .Chi, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Omega, .Nu],
    [.Gamma, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Phi, .Theta, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Rho, .Iota, .SigmaFinal],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Iota, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron, .Nu, .Omicron, .Iota, .Alpha, .Iota],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Alpha, .Iota]
  ]
theorem v0_95_pair : verseCount .Greek v0_95 = 105 ∧ verseTotal .Greek v0_95 = 11225 := ⟨rfl, rfl⟩

/-- 1 Timothy 6:5 (Pym 102, 10700). -/
def v0_96 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha, .Pi, .Alpha, .Rho, .Alpha, .Tau, .Rho, .Iota, .Beta, .Alpha, .Iota],
    [.Delta, .Iota, .Epsilon, .Phi, .Theta, .Alpha, .Rho, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Rho, .Eta, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Nu, .Omicron, .Mu, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Rho, .Iota, .Sigma, .Mu, .Omicron, .Nu],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Upsilon, .Sigma, .Epsilon, .Beta, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v0_96_pair : verseCount .Greek v0_96 = 102 ∧ verseTotal .Greek v0_96 = 10700 := ⟨rfl, rfl⟩

/-- 1 Timothy 6:6 (Pym 43, 3613). -/
def v0_97 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Omicron, .Rho, .Iota, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .SigmaFinal],
    [.Eta],
    [.Epsilon, .Upsilon, .Sigma, .Epsilon, .Beta, .Epsilon, .Iota, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Alpha, .Rho, .Kappa, .Epsilon, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_97_pair : verseCount .Greek v0_97 = 43 ∧ verseTotal .Greek v0_97 = 3613 := ⟨rfl, rfl⟩

/-- 1 Timothy 6:7 (Pym 59, 4007). -/
def v0_98 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Iota, .Sigma, .Eta, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Xi, .Epsilon, .Nu, .Epsilon, .Gamma, .Kappa, .Epsilon, .Iota, .Nu],
    [.Tau, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Theta, .Alpha]
  ]
theorem v0_98_pair : verseCount .Greek v0_98 = 59 ∧ verseTotal .Greek v0_98 = 4007 := ⟨rfl, rfl⟩

/-- 1 Timothy 6:8 (Pym 51, 5322). -/
def v0_99 : VerseOf .Greek := [
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Alpha, .Tau, .Rho, .Omicron, .Phi, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Kappa, .Epsilon, .Pi, .Alpha, .Sigma, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Kappa, .Epsilon, .Sigma, .Theta, .Eta, .Sigma, .Omicron, .Mu, .Epsilon, .Theta, .Alpha]
  ]
theorem v0_99_pair : verseCount .Greek v0_99 = 51 ∧ verseTotal .Greek v0_99 = 5322 := ⟨rfl, rfl⟩

/-- 1 Timothy 6:9 (Pym 141, 12516). -/
def v0_100 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Mu, .Pi, .Iota, .Pi, .Tau, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Gamma, .Iota, .Delta, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Omicron, .Eta, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Lambda, .Alpha, .Beta, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Beta, .Upsilon, .Theta, .Iota, .Zeta, .Omicron, .Upsilon, .Sigma, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Lambda, .Epsilon, .Theta, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omega, .Lambda, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v0_100_pair : verseCount .Greek v0_100 = 141 ∧ verseTotal .Greek v0_100 = 12516 := ⟨rfl, rfl⟩

/-- 1 Timothy 6:10 (Pym 115, 12254). -/
def v0_101 : VerseOf .Greek := [
    [.Rho, .Iota, .Zeta, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Kappa, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Phi, .Iota, .Lambda, .Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Iota, .Alpha],
    [.Eta, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Omicron, .Rho, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Pi, .Epsilon, .Pi, .Lambda, .Alpha, .Nu, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Pi, .Epsilon, .Iota, .Rho, .Alpha, .Nu],
    [.Omicron, .Delta, .Upsilon, .Nu, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v0_101_pair : verseCount .Greek v0_101 = 115 ∧ verseTotal .Greek v0_101 = 12254 := ⟨rfl, rfl⟩

/-- 1 Timothy 6:11 (Pym 83, 9495). -/
def v0_102 : VerseOf .Greek := [
    [.Sigma, .Upsilon],
    [.Delta, .Epsilon],
    [.Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Epsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Phi, .Epsilon, .Upsilon, .Gamma, .Epsilon],
    [.Delta, .Iota, .Omega, .Kappa, .Epsilon],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Epsilon, .Upsilon, .Sigma, .Epsilon, .Beta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu],
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta, .Nu],
    [.Pi, .Rho, .Alpha, .Upsilon, .Pi, .Alpha, .Theta, .Iota, .Alpha, .Nu]
  ]
theorem v0_102_pair : verseCount .Greek v0_102 = 83 ∧ verseTotal .Greek v0_102 = 9495 := ⟨rfl, rfl⟩

/-- 1 Timothy 6:12 (Pym 116, 15085). -/
def v0_103 : VerseOf .Greek := [
    [.Alpha, .Gamma, .Omega, .Nu, .Iota, .Zeta, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Alpha, .Gamma, .Omega, .Nu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Lambda, .Alpha, .Beta, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Upsilon],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Epsilon, .Kappa, .Lambda, .Eta, .Theta, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Lambda, .Eta, .Nu],
    [.Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omega, .Nu]
  ]
theorem v0_103_pair : verseCount .Greek v0_103 = 116 ∧ verseTotal .Greek v0_103 = 15085 := ⟨rfl, rfl⟩

/-- 1 Timothy 6:13 (Pym 114, 14961). -/
def v0_104 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Zeta, .Omega, .Omicron, .Gamma, .Omicron, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Omicron, .Nu, .Tau, .Iota, .Omicron, .Upsilon],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Lambda, .Eta, .Nu],
    [.Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Iota, .Alpha, .Nu]
  ]
theorem v0_104_pair : verseCount .Greek v0_104 = 114 ∧ verseTotal .Greek v0_104 = 14961 := ⟨rfl, rfl⟩

/-- 1 Timothy 6:14 (Pym 81, 10029). -/
def v0_105 : VerseOf .Greek := [
    [.Tau, .Eta, .Rho, .Eta, .Sigma, .Alpha, .Iota],
    [.Sigma, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta, .Nu],
    [.Alpha, .Sigma, .Pi, .Iota, .Lambda, .Omicron, .Nu],
    [.Alpha, .Nu, .Epsilon, .Pi, .Iota, .Lambda, .Eta, .Mu, .Pi, .Tau, .Omicron, .Nu],
    [.Mu, .Epsilon, .Chi, .Rho, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Phi, .Alpha, .Nu, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_105_pair : verseCount .Greek v0_105 = 81 ∧ verseTotal .Greek v0_105 = 10029 := ⟨rfl, rfl⟩

/-- 1 Timothy 6:15 (Pym 93, 11175). -/
def v0_106 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Delta, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon, .Iota, .Xi, .Epsilon, .Iota],
    [.Omicron],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Tau, .Eta, .SigmaFinal],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Omega, .Nu]
  ]
theorem v0_106_pair : verseCount .Greek v0_106 = 93 ∧ verseTotal .Greek v0_106 = 11175 := ⟨rfl, rfl⟩

/-- 1 Timothy 6:16 (Pym 98, 12676). -/
def v0_107 : VerseOf .Greek := [
    [.Omicron],
    [.Mu, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Alpha, .Theta, .Alpha, .Nu, .Alpha, .Sigma, .Iota, .Alpha, .Nu],
    [.Phi, .Omega, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omega, .Nu],
    [.Alpha, .Pi, .Rho, .Omicron, .Sigma, .Iota, .Tau, .Omicron, .Nu],
    [.Omicron, .Nu],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Omega],
    [.Tau, .Iota, .Mu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Rho, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Alpha, .Mu, .Eta, .Nu]
  ]
theorem v0_107_pair : verseCount .Greek v0_107 = 98 ∧ verseTotal .Greek v0_107 = 12676 := ⟨rfl, rfl⟩

/-- 1 Timothy 6:17 (Pym 130, 15595). -/
def v0_108 : VerseOf .Greek := [
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Nu, .Upsilon, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Epsilon],
    [.Mu, .Eta],
    [.Upsilon, .Psi, .Eta, .Lambda, .Omicron, .Phi, .Rho, .Omicron, .Nu, .Epsilon, .Iota, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Eta, .Lambda, .Pi, .Iota, .Kappa, .Epsilon, .Nu, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Delta, .Eta, .Lambda, .Omicron, .Tau, .Eta, .Tau, .Iota],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Pi, .Iota],
    [.Theta, .Epsilon, .Omega],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Rho, .Epsilon, .Chi, .Omicron, .Nu, .Tau, .Iota],
    [.Eta, .Mu, .Iota, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Lambda, .Alpha, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_108_pair : verseCount .Greek v0_108 = 130 ∧ verseTotal .Greek v0_108 = 15595 := ⟨rfl, rfl⟩

/-- 1 Timothy 6:18 (Pym 61, 5547). -/
def v0_109 : VerseOf .Greek := [
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Epsilon, .Rho, .Gamma, .Epsilon, .Iota, .Nu],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Upsilon, .Mu, .Epsilon, .Tau, .Alpha, .Delta, .Omicron, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Iota, .Kappa, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_109_pair : verseCount .Greek v0_109 = 61 ∧ verseTotal .Greek v0_109 = 5547 := ⟨rfl, rfl⟩

/-- 1 Timothy 6:19 (Pym 73, 7986). -/
def v0_110 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Theta, .Eta, .Sigma, .Alpha, .Upsilon, .Rho, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Mu, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Pi, .Iota, .Lambda, .Alpha, .Beta, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Nu, .Tau, .Omega, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .SigmaFinal]
  ]
theorem v0_110_pair : verseCount .Greek v0_110 = 73 ∧ verseTotal .Greek v0_110 = 7986 := ⟨rfl, rfl⟩

/-- 1 Timothy 6:20 (Pym 93, 13110). -/
def v0_111 : VerseOf .Greek := [
    [.Omega],
    [.Tau, .Iota, .Mu, .Omicron, .Theta, .Epsilon, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Theta, .Eta, .Kappa, .Eta, .Nu],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Xi, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Tau, .Rho, .Epsilon, .Pi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Beta, .Epsilon, .Beta, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Epsilon, .Nu, .Omicron, .Phi, .Omega, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Tau, .Iota, .Theta, .Epsilon, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omega, .Nu, .Upsilon, .Mu, .Omicron, .Upsilon],
    [.Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_111_pair : verseCount .Greek v0_111 = 93 ∧ verseTotal .Greek v0_111 = 13110 := ⟨rfl, rfl⟩

/-- 1 Timothy 6:21 (Pym 56, 5928). -/
def v0_112 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Eta, .Sigma, .Tau, .Omicron, .Chi, .Eta, .Sigma, .Alpha, .Nu],
    [.Eta],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Theta],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_112_pair : verseCount .Greek v0_112 = 56 ∧ verseTotal .Greek v0_112 = 5928 := ⟨rfl, rfl⟩
