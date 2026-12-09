/-!
# The Tapestry — NT 06-Ro, part 1 of 2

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


/-- Romans 1:1 (Pym 67, 8824). -/
def v0_0 : VerseOf .Greek := [
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Kappa, .Lambda, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Phi, .Omega, .Rho, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_0_pair : verseCount .Greek v0_0 = 67 ∧ verseTotal .Greek v0_0 = 8824 := ⟨rfl, rfl⟩

/-- Romans 1:2 (Pym 49, 6174). -/
def v0_1 : VerseOf .Greek := [
    [.Omicron],
    [.Pi, .Rho, .Omicron, .Epsilon, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Tau, .Omicron],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Gamma, .Rho, .Alpha, .Phi, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v0_1_pair : verseCount .Greek v0_1 = 49 ∧ verseTotal .Greek v0_1 = 6174 := ⟨rfl, rfl⟩

/-- Romans 1:3 (Pym 53, 6563). -/
def v0_2 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Kappa],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha]
  ]
theorem v0_2_pair : verseCount .Greek v0_2 = 53 ∧ verseTotal .Greek v0_2 = 6563 := ⟨rfl, rfl⟩

/-- Romans 1:4 (Pym 92, 14167). -/
def v0_3 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Rho, .Iota, .Sigma, .Theta, .Epsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Alpha, .Gamma, .Iota, .Omega, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_3_pair : verseCount .Greek v0_3 = 92 ∧ verseTotal .Greek v0_3 = 14167 := ⟨rfl, rfl⟩

/-- Romans 1:5 (Pym 84, 9359). -/
def v0_4 : VerseOf .Greek := [
    [.Delta, .Iota],
    [.Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Eta, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Kappa, .Omicron, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_4_pair : verseCount .Greek v0_4 = 84 ∧ verseTotal .Greek v0_4 = 9359 := ⟨rfl, rfl⟩

/-- Romans 1:6 (Pym 35, 4337). -/
def v0_5 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Lambda, .Eta, .Tau, .Omicron, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_5_pair : verseCount .Greek v0_5 = 35 ∧ verseTotal .Greek v0_5 = 4337 := ⟨rfl, rfl⟩

/-- Romans 1:7 (Pym 102, 12049). -/
def v0_6 : VerseOf .Greek := [
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Rho, .Omega, .Mu, .Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Lambda, .Eta, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Alpha, .Pi, .Omicron],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_6_pair : verseCount .Greek v0_6 = 102 ∧ verseTotal .Greek v0_6 = 12049 := ⟨rfl, rfl⟩

/-- Romans 1:8 (Pym 94, 17856). -/
def v0_7 : VerseOf .Greek := [
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Omicron, .Lambda, .Omega],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega]
  ]
theorem v0_7_pair : verseCount .Greek v0_7 = 94 ∧ verseTotal .Greek v0_7 = 17856 := ⟨rfl, rfl⟩

/-- Romans 1:9 (Pym 101, 17362). -/
def v0_8 : VerseOf .Greek := [
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omega],
    [.Lambda, .Alpha, .Tau, .Rho, .Epsilon, .Upsilon, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Alpha, .Delta, .Iota, .Alpha, .Lambda, .Epsilon, .Iota, .Pi, .Tau, .Omega, .SigmaFinal],
    [.Mu, .Nu, .Epsilon, .Iota, .Alpha, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Mu, .Alpha, .Iota]
  ]
theorem v0_8_pair : verseCount .Greek v0_8 = 101 ∧ verseTotal .Greek v0_8 = 17362 := ⟨rfl, rfl⟩

/-- Romans 1:10 (Pym 90, 12509). -/
def v0_9 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Omega, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Pi, .Omega, .SigmaFinal],
    [.Eta, .Delta, .Eta],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Upsilon, .Omicron, .Delta, .Omega, .Theta, .Eta, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_9_pair : verseCount .Greek v0_9 = 90 ∧ verseTotal .Greek v0_9 = 12509 := ⟨rfl, rfl⟩

/-- Romans 1:11 (Pym 72, 8399). -/
def v0_10 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Iota, .Pi, .Omicron, .Theta, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha, .Delta, .Omega],
    [.Chi, .Alpha, .Rho, .Iota, .Sigma, .Mu, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Kappa, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Sigma, .Tau, .Eta, .Rho, .Iota, .Chi, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_10_pair : verseCount .Greek v0_10 = 72 ∧ verseTotal .Greek v0_10 = 8399 := ⟨rfl, rfl⟩

/-- Romans 1:12 (Pym 69, 7920). -/
def v0_11 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Sigma, .Upsilon, .Mu, .Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_11_pair : verseCount .Greek v0_11 = 69 ∧ verseTotal .Greek v0_11 = 7920 := ⟨rfl, rfl⟩

/-- Romans 1:13 (Pym 136, 13998). -/
def v0_12 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Gamma, .Nu, .Omicron, .Epsilon, .Iota, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .Kappa, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Epsilon, .Theta, .Epsilon, .Mu, .Eta, .Nu],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Omega, .Lambda, .Upsilon, .Theta, .Eta, .Nu],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Upsilon, .Rho, .Omicron],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Sigma, .Chi, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_12_pair : verseCount .Greek v0_12 = 136 ∧ verseTotal .Greek v0_12 = 13998 := ⟨rfl, rfl⟩

/-- Romans 1:14 (Pym 53, 4443). -/
def v0_13 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Lambda, .Eta, .Sigma, .Iota, .Nu],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Rho, .Beta, .Alpha, .Rho, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Omicron, .Phi, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Omicron, .Eta, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Mu, .Iota]
  ]
theorem v0_13_pair : verseCount .Greek v0_13 = 53 ∧ verseTotal .Greek v0_13 = 4443 := ⟨rfl, rfl⟩

/-- Romans 1:15 (Pym 52, 6322). -/
def v0_14 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Mu, .Epsilon],
    [.Pi, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Rho, .Omega, .Mu, .Eta],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v0_14_pair : verseCount .Greek v0_14 = 52 ∧ verseTotal .Greek v0_14 = 6322 := ⟨rfl, rfl⟩

/-- Romans 1:16 (Pym 100, 12660). -/
def v0_15 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Pi, .Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Omicron, .Mu, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omega],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega],
    [.Tau, .Epsilon],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Nu, .Iota]
  ]
theorem v0_15_pair : verseCount .Greek v0_15 = 100 ∧ verseTotal .Greek v0_15 = 12660 := ⟨rfl, rfl⟩

/-- Romans 1:17 (Pym 94, 10778). -/
def v0_16 : VerseOf .Greek := [
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta],
    [.Gamma, .Alpha, .Rho],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Pi, .Tau, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Zeta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_16_pair : verseCount .Greek v0_16 = 94 ∧ verseTotal .Greek v0_16 = 10778 := ⟨rfl, rfl⟩

/-- Romans 1:18 (Pym 99, 9876). -/
def v0_17 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Pi, .Tau, .Epsilon, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Rho, .Gamma, .Eta],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Pi],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Alpha, .Sigma, .Epsilon, .Beta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Delta, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Delta, .Iota, .Kappa, .Iota, .Alpha],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Chi, .Omicron, .Nu, .Tau, .Omega, .Nu]
  ]
theorem v0_17_pair : verseCount .Greek v0_17 = 99 ∧ verseTotal .Greek v0_17 = 9876 := ⟨rfl, rfl⟩

/-- Romans 1:19 (Pym 65, 9023). -/
def v0_18 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron, .Tau, .Iota],
    [.Tau, .Omicron],
    [.Gamma, .Nu, .Omega, .Sigma, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Sigma, .Epsilon, .Nu]
  ]
theorem v0_18_pair : verseCount .Greek v0_18 = 65 ∧ verseTotal .Greek v0_18 = 9023 := ⟨rfl, rfl⟩

/-- Romans 1:20 (Pym 122, 13214). -/
def v0_19 : VerseOf .Greek := [
    [.Tau, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Omicron, .Rho, .Alpha, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron],
    [.Kappa, .Tau, .Iota, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Eta, .Mu, .Alpha, .Sigma, .Iota, .Nu],
    [.Nu, .Omicron, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Alpha],
    [.Kappa, .Alpha, .Theta, .Omicron, .Rho, .Alpha, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Tau, .Epsilon],
    [.Alpha, .Iota, .Delta, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Iota, .Omicron, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Pi, .Omicron, .Lambda, .Omicron, .Gamma, .Eta, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_19_pair : verseCount .Greek v0_19 = 122 ∧ verseTotal .Greek v0_19 = 13214 := ⟨rfl, rfl⟩

/-- Romans 1:21 (Pym 120, 14202). -/
def v0_20 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron, .Tau, .Iota],
    [.Gamma, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Chi],
    [.Omega, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Epsilon, .Delta, .Omicron, .Xi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Eta],
    [.Eta, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Mu, .Alpha, .Tau, .Alpha, .Iota, .Omega, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Kappa, .Omicron, .Tau, .Iota, .Sigma, .Theta, .Eta],
    [.Eta],
    [.Alpha, .Sigma, .Upsilon, .Nu, .Epsilon, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha]
  ]
theorem v0_20_pair : verseCount .Greek v0_20 = 120 ∧ verseTotal .Greek v0_20 = 14202 := ⟨rfl, rfl⟩

/-- Romans 1:22 (Pym 30, 3536). -/
def v0_21 : VerseOf .Greek := [
    [.Phi, .Alpha, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Sigma, .Omicron, .Phi, .Omicron, .Iota],
    [.Epsilon, .Mu, .Omega, .Rho, .Alpha, .Nu, .Theta, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_21_pair : verseCount .Greek v0_21 = 30 ∧ verseTotal .Greek v0_21 = 3536 := ⟨rfl, rfl⟩

/-- Romans 1:23 (Pym 100, 12543). -/
def v0_22 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Lambda, .Alpha, .Xi, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Phi, .Theta, .Alpha, .Rho, .Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Epsilon, .Iota, .Kappa, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Phi, .Theta, .Alpha, .Rho, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Tau, .Epsilon, .Iota, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Epsilon, .Tau, .Rho, .Alpha, .Pi, .Omicron, .Delta, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Pi, .Epsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_22_pair : verseCount .Greek v0_22 = 100 ∧ verseTotal .Greek v0_22 = 12543 := ⟨rfl, rfl⟩

/-- Romans 1:24 (Pym 102, 14083). -/
def v0_23 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Sigma, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Tau, .Iota, .Mu, .Alpha, .Zeta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_23_pair : verseCount .Greek v0_23 = 102 ∧ verseTotal .Greek v0_23 = 14083 := ⟨rfl, rfl⟩

/-- Romans 1:25 (Pym 128, 13614). -/
def v0_24 : VerseOf .Greek := [
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Eta, .Lambda, .Lambda, .Alpha, .Xi, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Epsilon, .Beta, .Alpha, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Tau, .Rho, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Tau, .Iota, .Sigma, .Epsilon, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Tau, .Iota, .Sigma, .Alpha, .Nu, .Tau, .Alpha],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Alpha, .Mu, .Eta, .Nu]
  ]
theorem v0_24_pair : verseCount .Greek v0_24 = 128 ∧ verseTotal .Greek v0_24 = 13614 := ⟨rfl, rfl⟩

/-- Romans 1:26 (Pym 102, 11818). -/
def v0_25 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Theta, .Eta],
    [.Alpha, .Tau, .Iota, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Iota],
    [.Tau, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Theta, .Eta, .Lambda, .Epsilon, .Iota, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Mu, .Epsilon, .Tau, .Eta, .Lambda, .Lambda, .Alpha, .Xi, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Phi, .Upsilon, .Sigma, .Iota, .Kappa, .Eta, .Nu],
    [.Chi, .Rho, .Eta, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Phi, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_25_pair : verseCount .Greek v0_25 = 102 ∧ verseTotal .Greek v0_25 = 11818 := ⟨rfl, rfl⟩

/-- Romans 1:27 (Pym 194, 19790). -/
def v0_26 : VerseOf .Greek := [
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Sigma, .Epsilon, .Nu, .Epsilon, .SigmaFinal],
    [.Alpha, .Phi, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Phi, .Upsilon, .Sigma, .Iota, .Kappa, .Eta, .Nu],
    [.Chi, .Rho, .Eta, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Eta, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Kappa, .Alpha, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Rho, .Epsilon, .Xi, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Sigma, .Epsilon, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Rho, .Sigma, .Epsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Sigma, .Chi, .Eta, .Mu, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Nu, .Tau, .Iota, .Mu, .Iota, .Sigma, .Theta, .Iota, .Alpha, .Nu],
    [.Eta, .Nu],
    [.Epsilon, .Delta, .Epsilon, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Lambda, .Alpha, .Nu, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_26_pair : verseCount .Greek v0_26 = 194 ∧ verseTotal .Greek v0_26 = 19790 := ⟨rfl, rfl⟩

/-- Romans 1:28 (Pym 98, 9287). -/
def v0_27 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Delta, .Omicron, .Kappa, .Iota, .Mu, .Alpha, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Delta, .Omicron, .Kappa, .Iota, .Mu, .Omicron, .Nu],
    [.Nu, .Omicron, .Upsilon, .Nu],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Theta, .Eta, .Kappa, .Omicron, .Nu, .Tau, .Alpha]
  ]
theorem v0_27_pair : verseCount .Greek v0_27 = 98 ∧ verseTotal .Greek v0_27 = 9287 := ⟨rfl, rfl⟩

/-- Romans 1:29 (Pym 93, 9526). -/
def v0_28 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Alpha, .Delta, .Iota, .Kappa, .Iota, .Alpha],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Iota, .Alpha],
    [.Pi, .Lambda, .Epsilon, .Omicron, .Nu, .Epsilon, .Xi, .Iota, .Alpha],
    [.Kappa, .Alpha, .Kappa, .Iota, .Alpha],
    [.Mu, .Epsilon, .Sigma, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Phi, .Theta, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Phi, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Delta, .Omicron, .Lambda, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Psi, .Iota, .Theta, .Upsilon, .Rho, .Iota, .Sigma, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v0_28_pair : verseCount .Greek v0_28 = 93 ∧ verseTotal .Greek v0_28 = 9526 := ⟨rfl, rfl⟩

/-- Romans 1:30 (Pym 77, 9157). -/
def v0_29 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Sigma, .Tau, .Upsilon, .Gamma, .Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Beta, .Rho, .Iota, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Eta, .Phi, .Alpha, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Lambda, .Alpha, .Zeta, .Omicron, .Nu, .Alpha, .SigmaFinal],
    [.Epsilon, .Phi, .Epsilon, .Upsilon, .Rho, .Epsilon, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Kappa, .Omega, .Nu],
    [.Gamma, .Omicron, .Nu, .Epsilon, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Pi, .Epsilon, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_29_pair : verseCount .Greek v0_29 = 77 ∧ verseTotal .Greek v0_29 = 9157 := ⟨rfl, rfl⟩

/-- Romans 1:31 (Pym 39, 5065). -/
def v0_30 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Upsilon, .Nu, .Epsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Sigma, .Upsilon, .Nu, .Theta, .Epsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Sigma, .Tau, .Omicron, .Rho, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Lambda, .Epsilon, .Eta, .Mu, .Omicron, .Nu, .Alpha, .SigmaFinal]
  ]
theorem v0_30_pair : verseCount .Greek v0_30 = 39 ∧ verseTotal .Greek v0_30 = 5065 := ⟨rfl, rfl⟩

/-- Romans 1:32 (Pym 128, 14439). -/
def v0_31 : VerseOf .Greek := [
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Iota],
    [.Tau, .Alpha],
    [.Tau, .Omicron, .Iota, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Rho, .Alpha, .Sigma, .Sigma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Xi, .Iota, .Omicron, .Iota],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Alpha, .Sigma, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_31_pair : verseCount .Greek v0_31 = 128 ∧ verseTotal .Greek v0_31 = 14439 := ⟨rfl, rfl⟩

/-- Romans 2:1 (Pym 99, 11258). -/
def v0_32 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Alpha, .Nu, .Alpha, .Pi, .Omicron, .Lambda, .Omicron, .Gamma, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Epsilon],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Rho, .Iota, .Nu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Omega],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Rho, .Alpha, .Sigma, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Rho, .Iota, .Nu, .Omega, .Nu]
  ]
theorem v0_32_pair : verseCount .Greek v0_32 = 99 ∧ verseTotal .Greek v0_32 = 11258 := ⟨rfl, rfl⟩

/-- Romans 2:2 (Pym 69, 7015). -/
def v0_33 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron],
    [.Kappa, .Rho, .Iota, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Alpha],
    [.Tau, .Omicron, .Iota, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Rho, .Alpha, .Sigma, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v0_33_pair : verseCount .Greek v0_33 = 69 ∧ verseTotal .Greek v0_33 = 7015 := ⟨rfl, rfl⟩

/-- Romans 2:3 (Pym 89, 13293). -/
def v0_34 : VerseOf .Greek := [
    [.Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Eta],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Epsilon],
    [.Omicron],
    [.Kappa, .Rho, .Iota, .Nu, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Alpha],
    [.Tau, .Omicron, .Iota, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Rho, .Alpha, .Sigma, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Upsilon],
    [.Epsilon, .Kappa, .Phi, .Epsilon, .Upsilon, .Xi, .Eta],
    [.Tau, .Omicron],
    [.Kappa, .Rho, .Iota, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_34_pair : verseCount .Greek v0_34 = 89 ∧ verseTotal .Greek v0_34 = 13293 := ⟨rfl, rfl⟩

/-- Romans 2:4 (Pym 113, 15390). -/
def v0_35 : VerseOf .Greek := [
    [.Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Rho, .Eta, .Sigma, .Tau, .Omicron, .Tau, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Omicron, .Chi, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Phi, .Rho, .Omicron, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Nu, .Omicron, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron],
    [.Chi, .Rho, .Eta, .Sigma, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Iota, .Alpha, .Nu],
    [.Sigma, .Epsilon],
    [.Alpha, .Gamma, .Epsilon, .Iota]
  ]
theorem v0_35_pair : verseCount .Greek v0_35 = 113 ∧ verseTotal .Greek v0_35 = 15390 := ⟨rfl, rfl⟩

/-- Romans 2:5 (Pym 111, 11233). -/
def v0_36 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Kappa, .Lambda, .Eta, .Rho, .Omicron, .Tau, .Eta, .Tau, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Eta, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Nu],
    [.Theta, .Eta, .Sigma, .Alpha, .Upsilon, .Rho, .Iota, .Zeta, .Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Rho, .Gamma, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Omicron, .Rho, .Gamma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Psi, .Epsilon, .Omega, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Kappa, .Rho, .Iota, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_36_pair : verseCount .Greek v0_36 = 111 ∧ verseTotal .Greek v0_36 = 11233 := ⟨rfl, rfl⟩

/-- Romans 2:6 (Pym 31, 4669). -/
def v0_37 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omega],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_37_pair : verseCount .Greek v0_37 = 31 ∧ verseTotal .Greek v0_37 = 4669 := ⟨rfl, rfl⟩

/-- Romans 2:7 (Pym 73, 6963). -/
def v0_38 : VerseOf .Greek := [
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Theta],
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Upsilon],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Mu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Theta, .Alpha, .Rho, .Sigma, .Iota, .Alpha, .Nu],
    [.Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu]
  ]
theorem v0_38_pair : verseCount .Greek v0_38 = 73 ∧ verseTotal .Greek v0_38 = 6963 := ⟨rfl, rfl⟩

/-- Romans 2:8 (Pym 70, 4025). -/
def v0_39 : VerseOf .Greek := [
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Xi],
    [.Epsilon, .Rho, .Iota, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Iota, .Theta, .Omicron, .Upsilon, .Sigma, .Iota],
    [.Tau, .Eta],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Pi, .Epsilon, .Iota, .Theta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Eta],
    [.Alpha, .Delta, .Iota, .Kappa, .Iota, .Alpha],
    [.Omicron, .Rho, .Gamma, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Upsilon, .Mu, .Omicron, .SigmaFinal]
  ]
theorem v0_39_pair : verseCount .Greek v0_39 = 70 ∧ verseTotal .Greek v0_39 = 4025 := ⟨rfl, rfl⟩

/-- Romans 2:9 (Pym 90, 12288). -/
def v0_40 : VerseOf .Greek := [
    [.Theta, .Lambda, .Iota, .Psi, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Epsilon, .Nu, .Omicron, .Chi, .Omega, .Rho, .Iota, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Tau, .Epsilon],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_40_pair : verseCount .Greek v0_40 = 90 ∧ verseTotal .Greek v0_40 = 12288 := ⟨rfl, rfl⟩

/-- Romans 2:10 (Pym 71, 7035). -/
def v0_41 : VerseOf .Greek := [
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Mu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omega],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omega],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega],
    [.Tau, .Epsilon],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Nu, .Iota]
  ]
theorem v0_41_pair : verseCount .Greek v0_41 = 71 ∧ verseTotal .Greek v0_41 = 7035 := ⟨rfl, rfl⟩

/-- Romans 2:11 (Pym 32, 5424). -/
def v0_42 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Lambda, .Eta, .Mu, .Psi, .Iota, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v0_42_pair : verseCount .Greek v0_42 = 32 ∧ verseTotal .Greek v0_42 = 5424 := ⟨rfl, rfl⟩

/-- Romans 2:12 (Pym 78, 7776). -/
def v0_43 : VerseOf .Greek := [
    [.Omicron, .Sigma, .Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Nu, .Omicron, .Mu, .Omega, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Omicron, .Mu, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Sigma, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Nu, .Omicron, .Mu, .Omega],
    [.Eta, .Mu, .Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Kappa, .Rho, .Iota, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_43_pair : verseCount .Greek v0_43 = 78 ∧ verseTotal .Greek v0_43 = 7776 := ⟨rfl, rfl⟩

/-- Romans 2:13 (Pym 67, 6751). -/
def v0_44 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Iota],
    [.Alpha, .Kappa, .Rho, .Omicron, .Alpha, .Tau, .Alpha, .Iota],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Tau, .Alpha, .Iota],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_44_pair : verseCount .Greek v0_44 = 67 ∧ verseTotal .Greek v0_44 = 6751 := ⟨rfl, rfl⟩

/-- Romans 2:14 (Pym 84, 10387). -/
def v0_45 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Tau, .Alpha],
    [.Mu, .Eta],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Phi, .Upsilon, .Sigma, .Epsilon, .Iota],
    [.Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Omega, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal]
  ]
theorem v0_45_pair : verseCount .Greek v0_45 = 84 ∧ verseTotal .Greek v0_45 = 10387 := ⟨rfl, rfl⟩

/-- Romans 2:15 (Pym 150, 21034). -/
def v0_46 : VerseOf .Greek := [
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu, .Delta, .Epsilon, .Iota, .Kappa, .Nu, .Upsilon, .Nu, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Gamma, .Rho, .Alpha, .Pi, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Sigma, .Upsilon, .Mu, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Delta, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha, .Xi, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Eta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omega, .Nu]
  ]
theorem v0_46_pair : verseCount .Greek v0_46 = 150 ∧ verseTotal .Greek v0_46 = 21034 := ⟨rfl, rfl⟩

/-- Romans 2:16 (Pym 74, 9537). -/
def v0_47 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Omicron, .Tau, .Epsilon],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Alpha],
    [.Kappa, .Rho, .Upsilon, .Pi, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_47_pair : verseCount .Greek v0_47 = 74 ∧ verseTotal .Greek v0_47 = 9537 := ⟨rfl, rfl⟩

/-- Romans 2:17 (Pym 55, 5470). -/
def v0_48 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Sigma, .Upsilon],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Nu, .Omicron, .Mu, .Alpha, .Zeta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Alpha, .Nu, .Alpha, .Pi, .Alpha, .Upsilon, .Eta],
    [.Nu, .Omicron, .Mu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Alpha, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v0_48_pair : verseCount .Greek v0_48 = 55 ∧ verseTotal .Greek v0_48 = 5470 := ⟨rfl, rfl⟩

/-- Romans 2:18 (Pym 67, 6721). -/
def v0_49 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Alpha, .Zeta, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Delta, .Iota, .Alpha, .Phi, .Epsilon, .Rho, .Omicron, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Tau, .Eta, .Chi, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_49_pair : verseCount .Greek v0_49 = 67 ∧ verseTotal .Greek v0_49 = 6721 := ⟨rfl, rfl⟩

/-- Romans 2:19 (Pym 48, 7457). -/
def v0_50 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Theta, .Alpha, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Delta, .Eta, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omega, .Nu],
    [.Phi, .Omega, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Sigma, .Kappa, .Omicron, .Tau, .Epsilon, .Iota]
  ]
theorem v0_50_pair : verseCount .Greek v0_50 = 48 ∧ verseTotal .Greek v0_50 = 7457 := ⟨rfl, rfl⟩

/-- Romans 2:20 (Pym 81, 12455). -/
def v0_51 : VerseOf .Greek := [
    [.Pi, .Alpha, .Iota, .Delta, .Epsilon, .Upsilon, .Tau, .Eta, .Nu],
    [.Alpha, .Phi, .Rho, .Omicron, .Nu, .Omega, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Nu, .Eta, .Pi, .Iota, .Omega, .Nu],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Mu, .Omicron, .Rho, .Phi, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Nu, .Omicron, .Mu, .Omega]
  ]
theorem v0_51_pair : verseCount .Greek v0_51 = 81 ∧ verseTotal .Greek v0_51 = 12455 := ⟨rfl, rfl⟩

/-- Romans 2:21 (Pym 63, 7205). -/
def v0_52 : VerseOf .Greek := [
    [.Omicron],
    [.Omicron, .Upsilon, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omega, .Nu],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Omega, .Nu],
    [.Mu, .Eta],
    [.Kappa, .Lambda, .Epsilon, .Pi, .Tau, .Epsilon, .Iota, .Nu],
    [.Kappa, .Lambda, .Epsilon, .Pi, .Tau, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_52_pair : verseCount .Greek v0_52 = 63 ∧ verseTotal .Greek v0_52 = 7205 := ⟨rfl, rfl⟩

/-- Romans 2:22 (Pym 58, 7063). -/
def v0_53 : VerseOf .Greek := [
    [.Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Mu, .Eta],
    [.Mu, .Omicron, .Iota, .Chi, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Mu, .Omicron, .Iota, .Chi, .Epsilon, .Upsilon, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Beta, .Delta, .Epsilon, .Lambda, .Upsilon, .Sigma, .Sigma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Alpha],
    [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Alpha],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Upsilon, .Lambda, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_53_pair : verseCount .Greek v0_53 = 58 ∧ verseTotal .Greek v0_53 = 7063 := ⟨rfl, rfl⟩

/-- Romans 2:23 (Pym 56, 6959). -/
def v0_54 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Nu, .Omicron, .Mu, .Omega],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Alpha, .Sigma, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Alpha, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Alpha, .Tau, .Iota, .Mu, .Alpha, .Zeta, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_54_pair : verseCount .Greek v0_54 = 56 ∧ verseTotal .Greek v0_54 = 6959 := ⟨rfl, rfl⟩

/-- Romans 2:24 (Pym 62, 6218). -/
def v0_55 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Delta, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota]
  ]
theorem v0_55_pair : verseCount .Greek v0_55 = 62 ∧ verseTotal .Greek v0_55 = 6218 := ⟨rfl, rfl⟩

/-- Romans 2:25 (Pym 85, 7464). -/
def v0_56 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta],
    [.Mu, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Omega, .Phi, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Pi, .Rho, .Alpha, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Alpha, .Tau, .Eta, .SigmaFinal],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Eta, .SigmaFinal],
    [.Eta],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta],
    [.Sigma, .Omicron, .Upsilon],
    [.Alpha, .Kappa, .Rho, .Omicron, .Beta, .Upsilon, .Sigma, .Tau, .Iota, .Alpha],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu]
  ]
theorem v0_56_pair : verseCount .Greek v0_56 = 85 ∧ verseTotal .Greek v0_56 = 7464 := ⟨rfl, rfl⟩

/-- Romans 2:26 (Pym 87, 10992). -/
def v0_57 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Eta],
    [.Alpha, .Kappa, .Rho, .Omicron, .Beta, .Upsilon, .Sigma, .Tau, .Iota, .Alpha],
    [.Tau, .Alpha],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Sigma, .Sigma, .Eta],
    [.Omicron, .Upsilon, .Chi],
    [.Eta],
    [.Alpha, .Kappa, .Rho, .Omicron, .Beta, .Upsilon, .Sigma, .Tau, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta, .Nu],
    [.Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_57_pair : verseCount .Greek v0_57 = 87 ∧ verseTotal .Greek v0_57 = 10992 := ⟨rfl, rfl⟩

/-- Romans 2:27 (Pym 86, 8586). -/
def v0_58 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Iota],
    [.Eta],
    [.Epsilon, .Kappa],
    [.Phi, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Kappa, .Rho, .Omicron, .Beta, .Upsilon, .Sigma, .Tau, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Tau, .Epsilon, .Lambda, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Sigma, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Alpha, .Tau, .Eta, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_58_pair : verseCount .Greek v0_58 = 86 ∧ verseTotal .Greek v0_58 = 8586 := ⟨rfl, rfl⟩

/-- Romans 2:28 (Pym 59, 8682). -/
def v0_59 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Eta],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega],
    [.Epsilon, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta]
  ]
theorem v0_59_pair : verseCount .Greek v0_59 = 59 ∧ verseTotal .Greek v0_59 = 8682 := ⟨rfl, rfl⟩

/-- Romans 2:29 (Pym 95, 11378). -/
def v0_60 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Rho, .Upsilon, .Pi, .Tau, .Omega],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Omicron],
    [.Epsilon, .Pi, .Alpha, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Xi],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_60_pair : verseCount .Greek v0_60 = 95 ∧ verseTotal .Greek v0_60 = 11378 := ⟨rfl, rfl⟩

/-- Romans 3:1 (Pym 50, 6848). -/
def v0_61 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Eta],
    [.Omega, .Phi, .Epsilon, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta, .SigmaFinal]
  ]
theorem v0_61_pair : verseCount .Greek v0_61 = 50 ∧ verseTotal .Greek v0_61 = 6848 := ⟨rfl, rfl⟩

/-- Romans 3:2 (Pym 60, 6920). -/
def v0_62 : VerseOf .Greek := [
    [.Pi, .Omicron, .Lambda, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Rho, .Omicron, .Pi, .Omicron, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Mu, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Alpha],
    [.Lambda, .Omicron, .Gamma, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_62_pair : verseCount .Greek v0_62 = 60 ∧ verseTotal .Greek v0_62 = 6920 := ⟨rfl, rfl⟩

/-- Romans 3:3 (Pym 62, 6970). -/
def v0_63 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Iota],
    [.Eta, .Pi, .Iota, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Eta],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Gamma, .Eta, .Sigma, .Epsilon, .Iota]
  ]
theorem v0_63_pair : verseCount .Greek v0_63 = 62 ∧ verseTotal .Greek v0_63 = 6970 := ⟨rfl, rfl⟩

/-- Romans 3:4 (Pym 119, 13448). -/
def v0_64 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Iota, .Tau, .Omicron],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Omega],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Psi, .Epsilon, .Upsilon, .Sigma, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Alpha, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Theta, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Iota, .Kappa, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Sigma, .Epsilon]
  ]
theorem v0_64_pair : verseCount .Greek v0_64 = 119 ∧ verseTotal .Greek v0_64 = 13448 := ⟨rfl, rfl⟩

/-- Romans 3:5 (Pym 95, 9927). -/
def v0_65 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Eta],
    [.Alpha, .Delta, .Iota, .Kappa, .Iota, .Alpha],
    [.Eta, .Mu, .Omega, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Sigma, .Upsilon, .Nu, .Iota, .Sigma, .Tau, .Eta, .Sigma, .Iota, .Nu],
    [.Tau, .Iota],
    [.Epsilon, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Mu, .Eta],
    [.Alpha, .Delta, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Pi, .Iota, .Phi, .Epsilon, .Rho, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Rho, .Gamma, .Eta, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega]
  ]
theorem v0_65_pair : verseCount .Greek v0_65 = 95 ∧ verseTotal .Greek v0_65 = 9927 := ⟨rfl, rfl⟩

/-- Romans 3:6 (Pym 36, 3155). -/
def v0_66 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Iota, .Tau, .Omicron],
    [.Epsilon, .Pi, .Epsilon, .Iota],
    [.Pi, .Omega, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu]
  ]
theorem v0_66_pair : verseCount .Greek v0_66 = 36 ∧ verseTotal .Greek v0_66 = 3155 := ⟨rfl, rfl⟩

/-- Romans 3:7 (Pym 90, 12487). -/
def v0_67 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Eta],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Mu, .Omega],
    [.Psi, .Epsilon, .Upsilon, .Sigma, .Mu, .Alpha, .Tau, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Iota],
    [.Epsilon, .Tau, .Iota],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Omega, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Nu, .Omicron, .Mu, .Alpha, .Iota]
  ]
theorem v0_67_pair : verseCount .Greek v0_67 = 90 ∧ verseTotal .Greek v0_67 = 12487 := ⟨rfl, rfl⟩

/-- Romans 3:8 (Pym 104, 9734). -/
def v0_68 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Omicron, .Upsilon, .Mu, .Epsilon, .Theta, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Phi, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Tau, .Alpha],
    [.Kappa, .Alpha, .Kappa, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Lambda, .Theta, .Eta],
    [.Tau, .Alpha],
    [.Alpha, .Gamma, .Alpha, .Theta, .Alpha],
    [.Omega, .Nu],
    [.Tau, .Omicron],
    [.Kappa, .Rho, .Iota, .Mu, .Alpha],
    [.Epsilon, .Nu, .Delta, .Iota, .Kappa, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_68_pair : verseCount .Greek v0_68 = 104 ∧ verseTotal .Greek v0_68 = 9734 := ⟨rfl, rfl⟩

/-- Romans 3:9 (Pym 81, 8576). -/
def v0_69 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Rho, .Omicron, .Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Eta, .Tau, .Iota, .Alpha, .Sigma, .Alpha, .Mu, .Epsilon, .Theta, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Nu, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Upsilon, .Phi],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Nu],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota]
  ]
theorem v0_69_pair : verseCount .Greek v0_69 = 81 ∧ verseTotal .Greek v0_69 = 8576 := ⟨rfl, rfl⟩

/-- Romans 3:10 (Pym 39, 3977). -/
def v0_70 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_70_pair : verseCount .Greek v0_70 = 39 ∧ verseTotal .Greek v0_70 = 3977 := ⟨rfl, rfl⟩

/-- Romans 3:11 (Pym 38, 5504). -/
def v0_71 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Sigma, .Upsilon, .Nu, .Iota, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Epsilon, .Kappa, .Zeta, .Eta, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu]
  ]
theorem v0_71_pair : verseCount .Greek v0_71 = 38 ∧ verseTotal .Greek v0_71 = 5504 := ⟨rfl, rfl⟩

/-- Romans 3:12 (Pym 66, 9027). -/
def v0_72 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Kappa, .Lambda, .Iota, .Nu, .Alpha, .Nu],
    [.Alpha, .Mu, .Alpha],
    [.Eta, .Chi, .Rho, .Epsilon, .Omega, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Omicron, .Iota, .Omega, .Nu],
    [.Chi, .Rho, .Eta, .Sigma, .Tau, .Omicron, .Tau, .Eta, .Tau, .Alpha],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_72_pair : verseCount .Greek v0_72 = 66 ∧ verseTotal .Greek v0_72 = 9027 := ⟨rfl, rfl⟩

/-- Romans 3:13 (Pym 79, 13336). -/
def v0_73 : VerseOf .Greek := [
    [.Tau, .Alpha, .Phi, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Omega, .Gamma, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Lambda, .Alpha, .Rho, .Upsilon, .Gamma, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Delta, .Omicron, .Lambda, .Iota, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Sigma, .Pi, .Iota, .Delta, .Omega, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Alpha],
    [.Chi, .Epsilon, .Iota, .Lambda, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_73_pair : verseCount .Greek v0_73 = 79 ∧ verseTotal .Greek v0_73 = 13336 := ⟨rfl, rfl⟩

/-- Romans 3:14 (Pym 28, 2648). -/
def v0_74 : VerseOf .Greek := [
    [.Omega, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha],
    [.Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Kappa, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Gamma, .Epsilon, .Mu, .Epsilon, .Iota]
  ]
theorem v0_74_pair : verseCount .Greek v0_74 = 28 ∧ verseTotal .Greek v0_74 = 2648 := ⟨rfl, rfl⟩

/-- Romans 3:15 (Pym 27, 3028). -/
def v0_75 : VerseOf .Greek := [
    [.Omicron, .Xi, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota],
    [.Pi, .Omicron, .Delta, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Kappa, .Chi, .Epsilon, .Alpha, .Iota],
    [.Alpha, .Iota, .Mu, .Alpha]
  ]
theorem v0_75_pair : verseCount .Greek v0_75 = 27 ∧ verseTotal .Greek v0_75 = 3028 := ⟨rfl, rfl⟩

/-- Romans 3:16 (Pym 38, 4976). -/
def v0_76 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Tau, .Rho, .Iota, .Mu, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Lambda, .Alpha, .Iota, .Pi, .Omega, .Rho, .Iota, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Omicron, .Delta, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_76_pair : verseCount .Greek v0_76 = 38 ∧ verseTotal .Greek v0_76 = 4976 := ⟨rfl, rfl⟩

/-- Romans 3:17 (Pym 24, 2205). -/
def v0_77 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Nu, .Omega, .Sigma, .Alpha, .Nu]
  ]
theorem v0_77_pair : verseCount .Greek v0_77 = 24 ∧ verseTotal .Greek v0_77 = 2205 := ⟨rfl, rfl⟩

/-- Romans 3:18 (Pym 41, 7079). -/
def v0_78 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Phi, .Omicron, .Beta, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Epsilon, .Nu, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_78_pair : verseCount .Greek v0_78 = 41 ∧ verseTotal .Greek v0_78 = 7079 := ⟨rfl, rfl⟩

/-- Romans 3:19 (Pym 92, 9706). -/
def v0_79 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Sigma, .Alpha],
    [.Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Nu, .Omicron, .Mu, .Omega],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Alpha, .Nu],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha],
    [.Phi, .Rho, .Alpha, .Gamma, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron, .Delta, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v0_79_pair : verseCount .Greek v0_79 = 92 ∧ verseTotal .Greek v0_79 = 9706 := ⟨rfl, rfl⟩

/-- Romans 3:20 (Pym 80, 9534). -/
def v0_80 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron, .Tau, .Iota],
    [.Epsilon, .Xi],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Sigma, .Alpha, .Rho, .Xi],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omega, .Sigma, .Iota, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_80_pair : verseCount .Greek v0_80 = 80 ∧ verseTotal .Greek v0_80 = 9534 := ⟨rfl, rfl⟩

/-- Romans 3:21 (Pym 78, 12521). -/
def v0_81 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu, .Iota],
    [.Delta, .Epsilon],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Tau, .Alpha, .Iota],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu]
  ]
theorem v0_81_pair : verseCount .Greek v0_81 = 78 ∧ verseTotal .Greek v0_81 = 12521 := ⟨rfl, rfl⟩

/-- Romans 3:22 (Pym 80, 10439). -/
def v0_82 : VerseOf .Greek := [
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Delta, .Iota, .Alpha, .Sigma, .Tau, .Omicron, .Lambda, .Eta]
  ]
theorem v0_82_pair : verseCount .Greek v0_82 = 80 ∧ verseTotal .Greek v0_82 = 10439 := ⟨rfl, rfl⟩

/-- Romans 3:23 (Pym 45, 5280). -/
def v0_83 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Eta, .Mu, .Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_83_pair : verseCount .Greek v0_83 = 45 ∧ verseTotal .Greek v0_83 = 5280 := ⟨rfl, rfl⟩

/-- Romans 3:24 (Pym 65, 10920). -/
def v0_84 : VerseOf .Greek := [
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Delta, .Omega, .Rho, .Epsilon, .Alpha, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Tau, .Rho, .Omega, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_84_pair : verseCount .Greek v0_84 = 65 ∧ verseTotal .Greek v0_84 = 10920 := ⟨rfl, rfl⟩

/-- Romans 3:25 (Pym 119, 14462). -/
def v0_85 : VerseOf .Greek := [
    [.Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Epsilon, .Theta, .Epsilon, .Tau, .Omicron],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Iota, .Lambda, .Alpha, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Nu, .Delta, .Epsilon, .Iota, .Xi, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Omicron, .Tau, .Omega, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Eta, .Mu, .Alpha, .Tau, .Omega, .Nu]
  ]
theorem v0_85_pair : verseCount .Greek v0_85 = 119 ∧ verseTotal .Greek v0_85 = 14462 := ⟨rfl, rfl⟩

/-- Romans 3:26 (Pym 114, 13858). -/
def v0_86 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Nu, .Omicron, .Chi, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu, .Delta, .Epsilon, .Iota, .Xi, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Nu, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota, .Rho, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_86_pair : verseCount .Greek v0_86 = 114 ∧ verseTotal .Greek v0_86 = 13858 := ⟨rfl, rfl⟩

/-- Romans 3:27 (Pym 69, 9634). -/
def v0_87 : VerseOf .Greek := [
    [.Pi, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Eta],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Sigma, .Iota, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Kappa, .Lambda, .Epsilon, .Iota, .Sigma, .Theta, .Eta],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_87_pair : verseCount .Greek v0_87 = 69 ∧ verseTotal .Greek v0_87 = 9634 := ⟨rfl, rfl⟩

/-- Romans 3:28 (Pym 53, 6147). -/
def v0_88 : VerseOf .Greek := [
    [.Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Upsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_88_pair : verseCount .Greek v0_88 = 53 ∧ verseTotal .Greek v0_88 = 6147 := ⟨rfl, rfl⟩

/-- Romans 3:29 (Pym 42, 5018). -/
def v0_89 : VerseOf .Greek := [
    [.Eta],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu]
  ]
theorem v0_89_pair : verseCount .Greek v0_89 = 42 ∧ verseTotal .Greek v0_89 = 5018 := ⟨rfl, rfl⟩

/-- Romans 3:30 (Pym 69, 7685). -/
def v0_90 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Rho],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Sigma, .Epsilon, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta, .Nu],
    [.Epsilon, .Kappa],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Rho, .Omicron, .Beta, .Upsilon, .Sigma, .Tau, .Iota, .Alpha, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_90_pair : verseCount .Greek v0_90 = 69 ∧ verseTotal .Greek v0_90 = 7685 := ⟨rfl, rfl⟩

/-- Romans 3:31 (Pym 59, 5532). -/
def v0_91 : VerseOf .Greek := [
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Mu, .Eta],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Iota, .Tau, .Omicron],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Iota, .Sigma, .Tau, .Alpha, .Nu, .Omicron, .Mu, .Epsilon, .Nu]
  ]
theorem v0_91_pair : verseCount .Greek v0_91 = 59 ∧ verseTotal .Greek v0_91 = 5532 := ⟨rfl, rfl⟩

/-- Romans 4:1 (Pym 52, 5008). -/
def v0_92 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Upsilon, .Rho, .Eta, .Kappa, .Epsilon, .Nu, .Alpha, .Iota],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Pi, .Alpha, .Tau, .Omicron, .Rho, .Alpha],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha]
  ]
theorem v0_92_pair : verseCount .Greek v0_92 = 52 ∧ verseTotal .Greek v0_92 = 5008 := ⟨rfl, rfl⟩

/-- Romans 4:2 (Pym 51, 4959). -/
def v0_93 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Epsilon, .Xi],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Epsilon, .Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Theta, .Eta],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Mu, .Alpha],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Nu]
  ]
theorem v0_93_pair : verseCount .Greek v0_93 = 51 ∧ verseTotal .Greek v0_93 = 4959 := ⟨rfl, rfl⟩

/-- Romans 4:3 (Pym 68, 7315). -/
def v0_94 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Eta],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu]
  ]
theorem v0_94_pair : verseCount .Greek v0_94 = 68 ∧ verseTotal .Greek v0_94 = 7315 := ⟨rfl, rfl⟩

/-- Romans 4:4 (Pym 57, 5826). -/
def v0_95 : VerseOf .Greek := [
    [.Tau, .Omega],
    [.Delta, .Epsilon],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omega],
    [.Omicron],
    [.Mu, .Iota, .Sigma, .Theta, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Eta, .Mu, .Alpha]
  ]
theorem v0_95_pair : verseCount .Greek v0_95 = 57 ∧ verseTotal .Greek v0_95 = 5826 := ⟨rfl, rfl⟩

/-- Romans 4:5 (Pym 87, 9142). -/
def v0_96 : VerseOf .Greek := [
    [.Tau, .Omega],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omega],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Sigma, .Epsilon, .Beta, .Eta],
    [.Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu]
  ]
theorem v0_96_pair : verseCount .Greek v0_96 = 87 ∧ verseTotal .Greek v0_96 = 9142 := ⟨rfl, rfl⟩

/-- Romans 4:6 (Pym 80, 9032). -/
def v0_97 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Alpha, .Pi, .Epsilon, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Sigma, .Mu, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Omega],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu]
  ]
theorem v0_97_pair : verseCount .Greek v0_97 = 80 ∧ verseTotal .Greek v0_97 = 9032 := ⟨rfl, rfl⟩

/-- Romans 4:7 (Pym 55, 4733). -/
def v0_98 : VerseOf .Greek := [
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .Iota],
    [.Omega, .Nu],
    [.Alpha, .Phi, .Epsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Iota],
    [.Alpha, .Nu, .Omicron, .Mu, .Iota, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Kappa, .Alpha, .Lambda, .Upsilon, .Phi, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Iota]
  ]
theorem v0_98_pair : verseCount .Greek v0_98 = 55 ∧ verseTotal .Greek v0_98 = 4733 := ⟨rfl, rfl⟩

/-- Romans 4:8 (Pym 41, 3524). -/
def v0_99 : VerseOf .Greek := [
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Eta, .Tau, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Nu]
  ]
theorem v0_99_pair : verseCount .Greek v0_99 = 41 ∧ verseTotal .Greek v0_99 = 3524 := ⟨rfl, rfl⟩

/-- Romans 4:9 (Pym 102, 8807). -/
def v0_100 : VerseOf .Greek := [
    [.Omicron],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta, .Nu],
    [.Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Kappa, .Rho, .Omicron, .Beta, .Upsilon, .Sigma, .Tau, .Iota, .Alpha, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Theta, .Eta],
    [.Tau, .Omega],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu]
  ]
theorem v0_100_pair : verseCount .Greek v0_100 = 102 ∧ verseTotal .Greek v0_100 = 8807 := ⟨rfl, rfl⟩

/-- Romans 4:10 (Pym 69, 6578). -/
def v0_101 : VerseOf .Greek := [
    [.Pi, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta],
    [.Omicron, .Nu, .Tau, .Iota],
    [.Eta],
    [.Epsilon, .Nu],
    [.Alpha, .Kappa, .Rho, .Omicron, .Beta, .Upsilon, .Sigma, .Tau, .Iota, .Alpha],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Nu],
    [.Alpha, .Kappa, .Rho, .Omicron, .Beta, .Upsilon, .Sigma, .Tau, .Iota, .Alpha]
  ]
theorem v0_101_pair : verseCount .Greek v0_101 = 69 ∧ verseTotal .Greek v0_101 = 6578 := ⟨rfl, rfl⟩

/-- Romans 4:11 (Pym 163, 18819). -/
def v0_102 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta, .SigmaFinal],
    [.Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .Delta, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Kappa, .Rho, .Omicron, .Beta, .Upsilon, .Sigma, .Tau, .Iota, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Delta, .Iota],
    [.Alpha, .Kappa, .Rho, .Omicron, .Beta, .Upsilon, .Sigma, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu]
  ]
theorem v0_102_pair : verseCount .Greek v0_102 = 163 ∧ verseTotal .Greek v0_102 = 18819 := ⟨rfl, rfl⟩

/-- Romans 4:12 (Pym 114, 13433). -/
def v0_103 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Kappa],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta, .SigmaFinal],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Tau, .Omicron, .Iota, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Chi, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Kappa, .Rho, .Omicron, .Beta, .Upsilon, .Sigma, .Tau, .Iota, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu]
  ]
theorem v0_103_pair : verseCount .Greek v0_103 = 114 ∧ verseTotal .Greek v0_103 = 13433 := ⟨rfl, rfl⟩

/-- Romans 4:13 (Pym 100, 10845). -/
def v0_104 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Iota, .Alpha],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Eta],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha],
    [.Tau, .Omega],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Eta],
    [.Tau, .Omega],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_104_pair : verseCount .Greek v0_104 = 100 ∧ verseTotal .Greek v0_104 = 10845 := ⟨rfl, rfl⟩

/-- Romans 4:14 (Pym 63, 4269). -/
def v0_105 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Iota],
    [.Epsilon, .Kappa],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Omicron, .Iota],
    [.Kappa, .Epsilon, .Kappa, .Epsilon, .Nu, .Omega, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Eta, .Rho, .Gamma, .Eta, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha]
  ]
theorem v0_105_pair : verseCount .Greek v0_105 = 63 ∧ verseTotal .Greek v0_105 = 4269 := ⟨rfl, rfl⟩

/-- Romans 4:15 (Pym 56, 4626). -/
def v0_106 : VerseOf .Greek := [
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Omicron, .Rho, .Gamma, .Eta, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Alpha, .Sigma, .Iota, .SigmaFinal]
  ]
theorem v0_106_pair : verseCount .Greek v0_106 = 56 ∧ verseTotal .Greek v0_106 = 4626 := ⟨rfl, rfl⟩

/-- Romans 4:16 (Pym 139, 17210). -/
def v0_107 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Kappa],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Beta, .Epsilon, .Beta, .Alpha, .Iota, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omega],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Tau, .Omega],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Epsilon, .Kappa],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_107_pair : verseCount .Greek v0_107 = 139 ∧ verseTotal .Greek v0_107 = 17210 := ⟨rfl, rfl⟩

/-- Romans 4:17 (Pym 120, 15950). -/
def v0_108 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Tau, .Epsilon, .Theta, .Epsilon, .Iota, .Kappa, .Alpha],
    [.Sigma, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Nu, .Alpha, .Nu, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Zeta, .Omega, .Omicron, .Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Alpha],
    [.Mu, .Eta],
    [.Omicron, .Nu, .Tau, .Alpha],
    [.Omega, .SigmaFinal],
    [.Omicron, .Nu, .Tau, .Alpha]
  ]
theorem v0_108_pair : verseCount .Greek v0_108 = 120 ∧ verseTotal .Greek v0_108 = 15950 := ⟨rfl, rfl⟩

/-- Romans 4:18 (Pym 100, 10992). -/
def v0_109 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Alpha],
    [.Epsilon, .Pi],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Epsilon, .Iota, .Rho, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_109_pair : verseCount .Greek v0_109 = 100 ∧ verseTotal .Greek v0_109 = 10992 := ⟨rfl, rfl⟩

/-- Romans 4:19 (Pym 107, 13431). -/
def v0_110 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Nu, .Omicron, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Nu, .Epsilon, .Nu, .Epsilon, .Kappa, .Rho, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu, .Tau, .Alpha, .Epsilon, .Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Rho, .Alpha, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Rho, .Alpha, .SigmaFinal]
  ]
theorem v0_110_pair : verseCount .Greek v0_110 = 107 ∧ verseTotal .Greek v0_110 = 13431 := ⟨rfl, rfl⟩

/-- Romans 4:20 (Pym 81, 8690). -/
def v0_111 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Delta, .Iota, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Tau, .Eta],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Iota, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Nu, .Epsilon, .Delta, .Upsilon, .Nu, .Alpha, .Mu, .Omega, .Theta, .Eta],
    [.Tau, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v0_111_pair : verseCount .Greek v0_111 = 81 ∧ verseTotal .Greek v0_111 = 8690 := ⟨rfl, rfl⟩

/-- Romans 4:21 (Pym 52, 4116). -/
def v0_112 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Lambda, .Eta, .Rho, .Omicron, .Phi, .Omicron, .Rho, .Eta, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Epsilon, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Lambda, .Tau, .Alpha, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota]
  ]
theorem v0_112_pair : verseCount .Greek v0_112 = 52 ∧ verseTotal .Greek v0_112 = 4116 := ⟨rfl, rfl⟩

/-- Romans 4:22 (Pym 29, 2958). -/
def v0_113 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Epsilon, .Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu]
  ]
theorem v0_113_pair : verseCount .Greek v0_113 = 29 ∧ verseTotal .Greek v0_113 = 2958 := ⟨rfl, rfl⟩

/-- Romans 4:23 (Pym 38, 4447). -/
def v0_114 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Delta, .Epsilon],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_114_pair : verseCount .Greek v0_114 = 38 ∧ verseTotal .Greek v0_114 = 4447 := ⟨rfl, rfl⟩

/-- Romans 4:24 (Pym 89, 8152). -/
def v0_115 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Alpha, .Nu, .Tau, .Alpha],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu]
  ]
theorem v0_115_pair : verseCount .Greek v0_115 = 89 ∧ verseTotal .Greek v0_115 = 8152 := ⟨rfl, rfl⟩

/-- Romans 4:25 (Pym 58, 6005). -/
def v0_116 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Pi, .Tau, .Omega, .Mu, .Alpha, .Tau, .Alpha],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Gamma, .Epsilon, .Rho, .Theta, .Eta],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Sigma, .Iota, .Nu],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_116_pair : verseCount .Greek v0_116 = 58 ∧ verseTotal .Greek v0_116 = 6005 := ⟨rfl, rfl⟩

/-- Romans 5:1 (Pym 76, 10610). -/
def v0_117 : VerseOf .Greek := [
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .Nu],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_117_pair : verseCount .Greek v0_117 = 76 ∧ verseTotal .Greek v0_117 = 10610 := ⟨rfl, rfl⟩

/-- Romans 5:2 (Pym 101, 11350). -/
def v0_118 : VerseOf .Greek := [
    [.Delta, .Iota],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Alpha, .Gamma, .Omega, .Gamma, .Eta, .Nu],
    [.Epsilon, .Sigma, .Chi, .Eta, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Eta],
    [.Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Omega, .Mu, .Epsilon, .Theta, .Alpha],
    [.Epsilon, .Pi],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_118_pair : verseCount .Greek v0_118 = 101 ∧ verseTotal .Greek v0_118 = 11350 := ⟨rfl, rfl⟩

/-- Romans 5:3 (Pym 76, 7770). -/
def v0_119 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Omega, .Mu, .Epsilon, .Theta, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Theta, .Lambda, .Iota, .Psi, .Epsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .Delta, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Eta],
    [.Theta, .Lambda, .Iota, .Psi, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_119_pair : verseCount .Greek v0_119 = 76 ∧ verseTotal .Greek v0_119 = 7770 := ⟨rfl, rfl⟩

/-- Romans 5:4 (Pym 32, 1236). -/
def v0_120 : VerseOf .Greek := [
    [.Eta],
    [.Delta, .Epsilon],
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Eta, .Nu],
    [.Eta],
    [.Delta, .Epsilon],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Eta],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Alpha]
  ]
theorem v0_120_pair : verseCount .Greek v0_120 = 32 ∧ verseTotal .Greek v0_120 = 1236 := ⟨rfl, rfl⟩

/-- Romans 5:5 (Pym 96, 10546). -/
def v0_121 : VerseOf .Greek := [
    [.Eta],
    [.Delta, .Epsilon],
    [.Epsilon, .Lambda, .Pi, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Epsilon, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Kappa, .Epsilon, .Chi, .Upsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Omicron, .Theta, .Epsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Iota, .Nu]
  ]
theorem v0_121_pair : verseCount .Greek v0_121 = 96 ∧ verseTotal .Greek v0_121 = 10546 := ⟨rfl, rfl⟩

/-- Romans 5:6 (Pym 60, 7914). -/
def v0_122 : VerseOf .Greek := [
    [.Epsilon, .Tau, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Omega, .Nu],
    [.Epsilon, .Tau, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Alpha, .Sigma, .Epsilon, .Beta, .Omega, .Nu],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Nu]
  ]
theorem v0_122_pair : verseCount .Greek v0_122 = 60 ∧ verseTotal .Greek v0_122 = 7914 := ⟨rfl, rfl⟩

/-- Romans 5:7 (Pym 73, 6704). -/
def v0_123 : VerseOf .Greek := [
    [.Mu, .Omicron, .Lambda, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Upsilon],
    [.Tau, .Alpha, .Chi, .Alpha],
    [.Tau, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Lambda, .Mu, .Alpha],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Epsilon, .Iota, .Nu]
  ]
theorem v0_123_pair : verseCount .Greek v0_123 = 73 ∧ verseTotal .Greek v0_123 = 6704 := ⟨rfl, rfl⟩

/-- Romans 5:8 (Pym 86, 12081). -/
def v0_124 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Iota, .Sigma, .Tau, .Eta, .Sigma, .Iota, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Tau, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omega, .Nu],
    [.Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Eta, .Mu, .Omega, .Nu],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Nu]
  ]
theorem v0_124_pair : verseCount .Greek v0_124 = 86 ∧ verseTotal .Greek v0_124 = 12081 := ⟨rfl, rfl⟩

/-- Romans 5:9 (Pym 72, 9920). -/
def v0_125 : VerseOf .Greek := [
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega],
    [.Omicron, .Upsilon, .Nu],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Nu, .Upsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Theta, .Eta, .Sigma, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Rho, .Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_125_pair : verseCount .Greek v0_125 = 72 ∧ verseTotal .Greek v0_125 = 9920 := ⟨rfl, rfl⟩

/-- Romans 5:10 (Pym 104, 14253). -/
def v0_126 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Chi, .Theta, .Rho, .Omicron, .Iota],
    [.Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Eta, .Lambda, .Lambda, .Alpha, .Gamma, .Eta, .Mu, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Lambda, .Alpha, .Gamma, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Omega, .Theta, .Eta, .Sigma, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Zeta, .Omega, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_126_pair : verseCount .Greek v0_126 = 104 ∧ verseTotal .Greek v0_126 = 14253 := ⟨rfl, rfl⟩

/-- Romans 5:11 (Pym 89, 11857). -/
def v0_127 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota],
    [.Omicron, .Upsilon],
    [.Nu, .Upsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Lambda, .Alpha, .Gamma, .Eta, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Mu, .Epsilon, .Nu]
  ]
theorem v0_127_pair : verseCount .Greek v0_127 = 89 ∧ verseTotal .Greek v0_127 = 11857 := ⟨rfl, rfl⟩

/-- Romans 5:12 (Pym 137, 15645). -/
def v0_128 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Delta, .Iota],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Eta],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Phi],
    [.Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .Rho, .Tau, .Omicron, .Nu]
  ]
theorem v0_128_pair : verseCount .Greek v0_128 = 137 ∧ verseTotal .Greek v0_128 = 15645 := ⟨rfl, rfl⟩

/-- Romans 5:13 (Pym 62, 5925). -/
def v0_129 : VerseOf .Greek := [
    [.Alpha, .Chi, .Rho, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Eta, .Nu],
    [.Epsilon, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Lambda, .Lambda, .Omicron, .Gamma, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_129_pair : verseCount .Greek v0_129 = 62 ∧ verseTotal .Greek v0_129 = 5925 := ⟨rfl, rfl⟩

/-- Romans 5:14 (Pym 121, 15344). -/
def v0_130 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Alpha, .Delta, .Alpha, .Mu],
    [.Mu, .Epsilon, .Chi, .Rho, .Iota],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Alpha, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Delta, .Alpha, .Mu],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Upsilon, .Pi, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_130_pair : verseCount .Greek v0_130 = 121 ∧ verseTotal .Greek v0_130 = 15344 := ⟨rfl, rfl⟩

/-- Romans 5:15 (Pym 173, 25725). -/
def v0_131 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon, .Chi],
    [.Omega, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Rho, .Alpha, .Pi, .Tau, .Omega, .Mu, .Alpha],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Chi, .Alpha, .Rho, .Iota, .Sigma, .Mu, .Alpha],
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Pi, .Tau, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Omicron, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Eta],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Delta, .Omega, .Rho, .Epsilon, .Alpha],
    [.Epsilon, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Iota],
    [.Tau, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu]
  ]
theorem v0_131_pair : verseCount .Greek v0_131 = 173 ∧ verseTotal .Greek v0_131 = 25725 := ⟨rfl, rfl⟩

/-- Romans 5:16 (Pym 107, 12942). -/
def v0_132 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Chi],
    [.Omega, .SigmaFinal],
    [.Delta, .Iota],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Delta, .Omega, .Rho, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Rho, .Iota, .Mu, .Alpha],
    [.Epsilon, .Xi],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Rho, .Iota, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Chi, .Alpha, .Rho, .Iota, .Sigma, .Mu, .Alpha],
    [.Epsilon, .Kappa],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Pi, .Tau, .Omega, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Mu, .Alpha]
  ]
theorem v0_132_pair : verseCount .Greek v0_132 = 107 ∧ verseTotal .Greek v0_132 = 12942 := ⟨rfl, rfl⟩

/-- Romans 5:17 (Pym 167, 20670). -/
def v0_133 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Pi, .Tau, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Omicron],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omega, .Rho, .Epsilon, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Zeta, .Omega, .Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_133_pair : verseCount .Greek v0_133 = 167 ∧ verseTotal .Greek v0_133 = 20670 := ⟨rfl, rfl⟩

/-- Romans 5:18 (Pym 115, 15687). -/
def v0_134 : VerseOf .Greek := [
    [.Alpha, .Rho, .Alpha],
    [.Omicron, .Upsilon, .Nu],
    [.Omega, .SigmaFinal],
    [.Delta, .Iota],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Pi, .Tau, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Rho, .Iota, .Mu, .Alpha],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Sigma, .Iota, .Nu],
    [.Zeta, .Omega, .Eta, .SigmaFinal]
  ]
theorem v0_134_pair : verseCount .Greek v0_134 = 115 ∧ verseTotal .Greek v0_134 = 15687 := ⟨rfl, rfl⟩

/-- Romans 5:19 (Pym 124, 13878). -/
def v0_135 : VerseOf .Greek := [
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Omicron, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Tau, .Alpha, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Kappa, .Omicron, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Tau, .Alpha, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota]
  ]
theorem v0_135_pair : verseCount .Greek v0_135 = 124 ∧ verseTotal .Greek v0_135 = 13878 := ⟨rfl, rfl⟩

/-- Romans 5:20 (Pym 84, 7415). -/
def v0_136 : VerseOf .Greek := [
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Lambda, .Epsilon, .Omicron, .Nu, .Alpha, .Sigma, .Eta],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Rho, .Alpha, .Pi, .Tau, .Omega, .Mu, .Alpha],
    [.Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Lambda, .Epsilon, .Omicron, .Nu, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Eta],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Epsilon, .Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Eta],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal]
  ]
theorem v0_136_pair : verseCount .Greek v0_136 = 84 ∧ verseTotal .Greek v0_136 = 7415 := ⟨rfl, rfl⟩

/-- Romans 5:21 (Pym 116, 16617). -/
def v0_137 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Epsilon, .Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Eta],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omega],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .Sigma, .Eta],
    [.Delta, .Iota, .Alpha],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_137_pair : verseCount .Greek v0_137 = 116 ∧ verseTotal .Greek v0_137 = 16617 := ⟨rfl, rfl⟩

/-- Romans 6:1 (Pym 48, 4770). -/
def v0_138 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota, .Mu, .Epsilon, .Nu, .Omega, .Mu, .Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Eta],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Pi, .Lambda, .Epsilon, .Omicron, .Nu, .Alpha, .Sigma, .Eta]
  ]
theorem v0_138_pair : verseCount .Greek v0_138 = 48 ∧ verseTotal .Greek v0_138 = 4770 := ⟨rfl, rfl⟩

/-- Romans 6:2 (Pym 54, 4812). -/
def v0_139 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Iota, .Tau, .Omicron],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Omicron, .Mu, .Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Tau, .Iota],
    [.Zeta, .Eta, .Sigma, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta]
  ]
theorem v0_139_pair : verseCount .Greek v0_139 = 54 ∧ verseTotal .Greek v0_139 = 4812 := ⟨rfl, rfl⟩

/-- Romans 6:3 (Pym 74, 7172). -/
def v0_140 : VerseOf .Greek := [
    [.Eta],
    [.Alpha, .Gamma, .Nu, .Omicron, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Sigma, .Omicron, .Iota],
    [.Epsilon, .Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Eta, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Eta, .Mu, .Epsilon, .Nu]
  ]
theorem v0_140_pair : verseCount .Greek v0_140 = 74 ∧ verseTotal .Greek v0_140 = 7172 := ⟨rfl, rfl⟩

/-- Romans 6:4 (Pym 138, 18562). -/
def v0_141 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Tau, .Alpha, .Phi, .Eta, .Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Eta, .Gamma, .Epsilon, .Rho, .Theta, .Eta],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota, .Nu, .Omicron, .Tau, .Eta, .Tau, .Iota],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Eta, .Sigma, .Omega, .Mu, .Epsilon, .Nu]
  ]
theorem v0_141_pair : verseCount .Greek v0_141 = 138 ∧ verseTotal .Greek v0_141 = 18562 := ⟨rfl, rfl⟩

/-- Romans 6:5 (Pym 75, 10168). -/
def v0_142 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Sigma, .Upsilon, .Mu, .Phi, .Upsilon, .Tau, .Omicron, .Iota],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Alpha, .Mu, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Omicron, .Mu, .Epsilon, .Theta, .Alpha]
  ]
theorem v0_142_pair : verseCount .Greek v0_142 = 75 ∧ verseTotal .Greek v0_142 = 10168 := ⟨rfl, rfl⟩

/-- Romans 6:6 (Pym 111, 14591). -/
def v0_143 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Lambda, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Theta, .Eta],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Gamma, .Eta, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Eta, .Kappa, .Epsilon, .Tau, .Iota],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Eta],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha]
  ]
theorem v0_143_pair : verseCount .Greek v0_143 = 111 ∧ verseTotal .Greek v0_143 = 14591 := ⟨rfl, rfl⟩

/-- Romans 6:7 (Pym 37, 3712). -/
def v0_144 : VerseOf .Greek := [
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Omega, .Nu],
    [.Delta, .Epsilon, .Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Tau, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_144_pair : verseCount .Greek v0_144 = 37 ∧ verseTotal .Greek v0_144 = 3712 := ⟨rfl, rfl⟩

/-- Romans 6:8 (Pym 52, 7047). -/
def v0_145 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Omicron, .Mu, .Epsilon, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Zeta, .Eta, .Sigma, .Omicron, .Mu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_145_pair : verseCount .Greek v0_145 = 52 ∧ verseTotal .Greek v0_145 = 7047 := ⟨rfl, rfl⟩

/-- Romans 6:9 (Pym 75, 8656). -/
def v0_146 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Delta, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Alpha, .Pi, .Omicron, .Theta, .Nu, .Eta, .Sigma, .Kappa, .Epsilon, .Iota],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon, .Upsilon, .Epsilon, .Iota]
  ]
theorem v0_146_pair : verseCount .Greek v0_146 = 75 ∧ verseTotal .Greek v0_146 = 8656 := ⟨rfl, rfl⟩

/-- Romans 6:10 (Pym 47, 4007). -/
def v0_147 : VerseOf .Greek := [
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Nu],
    [.Epsilon, .Phi, .Alpha, .Pi, .Alpha, .Xi],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Zeta, .Eta],
    [.Zeta, .Eta],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v0_147_pair : verseCount .Greek v0_147 = 47 ∧ verseTotal .Greek v0_147 = 4007 := ⟨rfl, rfl⟩

/-- Romans 6:11 (Pym 79, 11982). -/
def v0_148 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Zeta, .Omega, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_148_pair : verseCount .Greek v0_148 = 79 ∧ verseTotal .Greek v0_148 = 11982 := ⟨rfl, rfl⟩

/-- Romans 6:12 (Pym 75, 11813). -/
def v0_149 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Omicron, .Upsilon, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .Epsilon, .Tau, .Omega],
    [.Eta],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Theta, .Nu, .Eta, .Tau, .Omega],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Upsilon, .Pi, .Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_149_pair : verseCount .Greek v0_149 = 75 ∧ verseTotal .Greek v0_149 = 11813 := ⟨rfl, rfl⟩

/-- Romans 6:13 (Pym 123, 16715). -/
def v0_150 : VerseOf .Greek := [
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Alpha, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Alpha],
    [.Mu, .Epsilon, .Lambda, .Eta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Pi, .Lambda, .Alpha],
    [.Alpha, .Delta, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Eta],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Omega, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Zeta, .Omega, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Mu, .Epsilon, .Lambda, .Eta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Pi, .Lambda, .Alpha],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v0_150_pair : verseCount .Greek v0_150 = 123 ∧ verseTotal .Greek v0_150 = 16715 := ⟨rfl, rfl⟩

/-- Romans 6:14 (Pym 54, 6754). -/
def v0_151 : VerseOf .Greek := [
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Iota],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Upsilon, .Pi, .Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Upsilon, .Pi, .Omicron],
    [.Chi, .Alpha, .Rho, .Iota, .Nu]
  ]
theorem v0_151_pair : verseCount .Greek v0_151 = 54 ∧ verseTotal .Greek v0_151 = 6754 := ⟨rfl, rfl⟩

/-- Romans 6:15 (Pym 56, 6304). -/
def v0_152 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Eta, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Upsilon, .Pi, .Omicron],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Mu, .Eta],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Iota, .Tau, .Omicron]
  ]
theorem v0_152_pair : verseCount .Greek v0_152 = 56 ∧ verseTotal .Greek v0_152 = 6304 := ⟨rfl, rfl⟩

/-- Romans 6:16 (Pym 112, 13243). -/
def v0_153 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omega],
    [.Pi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Alpha, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Kappa, .Omicron, .Eta, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Omega],
    [.Upsilon, .Pi, .Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Eta, .Tau, .Omicron, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Eta],
    [.Upsilon, .Pi, .Alpha, .Kappa, .Omicron, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu]
  ]
theorem v0_153_pair : verseCount .Greek v0_153 = 112 ∧ verseTotal .Greek v0_153 = 13243 := ⟨rfl, rfl⟩

/-- Romans 6:17 (Pym 83, 9770). -/
def v0_154 : VerseOf .Greek := [
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Tau, .Epsilon],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Upsilon, .Pi, .Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omicron, .Theta, .Eta, .Tau, .Epsilon],
    [.Tau, .Upsilon, .Pi, .Omicron, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Chi, .Eta, .SigmaFinal]
  ]
theorem v0_154_pair : verseCount .Greek v0_154 = 83 ∧ verseTotal .Greek v0_154 = 9770 := ⟨rfl, rfl⟩

/-- Romans 6:18 (Pym 52, 5956). -/
def v0_155 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Omega, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Delta, .Omicron, .Upsilon, .Lambda, .Omega, .Theta, .Eta, .Tau, .Epsilon],
    [.Tau, .Eta],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta]
  ]
theorem v0_155_pair : verseCount .Greek v0_155 = 52 ∧ verseTotal .Greek v0_155 = 5956 := ⟨rfl, rfl⟩

/-- Romans 6:19 (Pym 168, 19092). -/
def v0_156 : VerseOf .Greek := [
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Iota, .Nu, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Alpha],
    [.Mu, .Epsilon, .Lambda, .Eta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Alpha],
    [.Tau, .Eta],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Sigma, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Alpha, .Nu, .Omicron, .Mu, .Iota, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Nu, .Omicron, .Mu, .Iota, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Nu, .Upsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Alpha],
    [.Mu, .Epsilon, .Lambda, .Eta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Alpha],
    [.Tau, .Eta],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Alpha, .Sigma, .Mu, .Omicron, .Nu]
  ]
theorem v0_156_pair : verseCount .Greek v0_156 = 168 ∧ verseTotal .Greek v0_156 = 19092 := ⟨rfl, rfl⟩

/-- Romans 6:20 (Pym 50, 4565). -/
def v0_157 : VerseOf .Greek := [
    [.Omicron, .Tau, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota],
    [.Eta, .Tau, .Epsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Omicron, .Iota],
    [.Eta, .Tau, .Epsilon],
    [.Tau, .Eta],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta]
  ]
theorem v0_157_pair : verseCount .Greek v0_157 = 50 ∧ verseTotal .Greek v0_157 = 4565 := ⟨rfl, rfl⟩

/-- Romans 6:21 (Pym 67, 8302). -/
def v0_158 : VerseOf .Greek := [
    [.Tau, .Iota, .Nu, .Alpha],
    [.Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Epsilon, .Iota, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Phi],
    [.Omicron, .Iota, .SigmaFinal],
    [.Nu, .Upsilon, .Nu],
    [.Epsilon, .Pi, .Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omega, .Nu],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_158_pair : verseCount .Greek v0_158 = 67 ∧ verseTotal .Greek v0_158 = 8302 := ⟨rfl, rfl⟩

/-- Romans 6:22 (Pym 101, 13926). -/
def v0_159 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Omega, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omega, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Alpha, .Sigma, .Mu, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu]
  ]
theorem v0_159_pair : verseCount .Greek v0_159 = 101 ∧ verseTotal .Greek v0_159 = 13926 := ⟨rfl, rfl⟩

/-- Romans 6:23 (Pym 81, 14450). -/
def v0_160 : VerseOf .Greek := [
    [.Tau, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Psi, .Omega, .Nu, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Chi, .Alpha, .Rho, .Iota, .Sigma, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Zeta, .Omega, .Eta],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_160_pair : verseCount .Greek v0_160 = 81 ∧ verseTotal .Greek v0_160 = 14450 := ⟨rfl, rfl⟩

/-- Romans 7:1 (Pym 81, 10090). -/
def v0_161 : VerseOf .Greek := [
    [.Eta],
    [.Alpha, .Gamma, .Nu, .Omicron, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Lambda, .Alpha, .Lambda, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon, .Upsilon, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Phi],
    [.Omicron, .Sigma, .Omicron, .Nu],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Zeta, .Eta]
  ]
theorem v0_161_pair : verseCount .Greek v0_161 = 81 ∧ verseTotal .Greek v0_161 = 10090 := ⟨rfl, rfl⟩

/-- Romans 7:2 (Pym 86, 9209). -/
def v0_162 : VerseOf .Greek := [
    [.Eta],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Pi, .Alpha, .Nu, .Delta, .Rho, .Omicron, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Tau, .Omega],
    [.Zeta, .Omega, .Nu, .Tau, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Iota],
    [.Delta, .Epsilon, .Delta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Nu, .Omicron, .Mu, .Omega],
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Eta],
    [.Omicron],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Kappa, .Alpha, .Tau, .Eta, .Rho, .Gamma, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Delta, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v0_162_pair : verseCount .Greek v0_162 = 86 ∧ verseTotal .Greek v0_162 = 9209 := ⟨rfl, rfl⟩

/-- Romans 7:3 (Pym 143, 14546). -/
def v0_163 : VerseOf .Greek := [
    [.Alpha, .Rho, .Alpha],
    [.Omicron, .Upsilon, .Nu],
    [.Zeta, .Omega, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Delta, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Iota, .Chi, .Alpha, .Lambda, .Iota, .SigmaFinal],
    [.Chi, .Rho, .Eta, .Mu, .Alpha, .Tau, .Iota, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omega],
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Eta],
    [.Omicron],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Mu, .Omicron, .Iota, .Chi, .Alpha, .Lambda, .Iota, .Delta, .Alpha],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omega]
  ]
theorem v0_163_pair : verseCount .Greek v0_163 = 143 ∧ verseTotal .Greek v0_163 = 14546 := ⟨rfl, rfl⟩

/-- Romans 7:4 (Pym 125, 20890). -/
def v0_164 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Alpha, .Nu, .Alpha, .Tau, .Omega, .Theta, .Eta, .Tau, .Epsilon],
    [.Tau, .Omega],
    [.Nu, .Omicron, .Mu, .Omega],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omega],
    [.Tau, .Omega],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Epsilon, .Nu, .Tau, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Phi, .Omicron, .Rho, .Eta, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v0_164_pair : verseCount .Greek v0_164 = 125 ∧ verseTotal .Greek v0_164 = 20890 := ⟨rfl, rfl⟩

/-- Romans 7:5 (Pym 104, 12615). -/
def v0_165 : VerseOf .Greek := [
    [.Omicron, .Tau, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Eta, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Theta, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Eta, .Rho, .Gamma, .Epsilon, .Iota, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Lambda, .Epsilon, .Sigma, .Iota, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Phi, .Omicron, .Rho, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omega]
  ]
theorem v0_165_pair : verseCount .Greek v0_165 = 104 ∧ verseTotal .Greek v0_165 = 12615 := ⟨rfl, rfl⟩

/-- Romans 7:6 (Pym 115, 11938). -/
def v0_166 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu, .Iota],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Eta, .Rho, .Gamma, .Eta, .Theta, .Eta, .Mu, .Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omega],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Iota, .Chi, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota, .Nu, .Omicron, .Tau, .Eta, .Tau, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Lambda, .Alpha, .Iota, .Omicron, .Tau, .Eta, .Tau, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_166_pair : verseCount .Greek v0_166 = 115 ∧ verseTotal .Greek v0_166 = 11938 := ⟨rfl, rfl⟩

/-- Romans 7:7 (Pym 124, 10095). -/
def v0_167 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Mu, .Eta],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Iota, .Tau, .Omicron],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Nu, .Omega, .Nu],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Delta, .Iota, .Alpha],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Tau, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Delta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_167_pair : verseCount .Greek v0_167 = 124 ∧ verseTotal .Greek v0_167 = 10095 := ⟨rfl, rfl⟩

/-- Romans 7:8 (Pym 94, 8330). -/
def v0_168 : VerseOf .Greek := [
    [.Alpha, .Phi, .Omicron, .Rho, .Mu, .Eta, .Nu],
    [.Delta, .Epsilon],
    [.Lambda, .Alpha, .Beta, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Eta],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Iota, .Rho, .Gamma, .Alpha, .Sigma, .Alpha, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .Nu],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Nu, .Epsilon, .Kappa, .Rho, .Alpha]
  ]
theorem v0_168_pair : verseCount .Greek v0_168 = 94 ∧ verseTotal .Greek v0_168 = 8330 := ⟨rfl, rfl⟩

/-- Romans 7:9 (Pym 59, 7363). -/
def v0_169 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Epsilon, .Zeta, .Omega, .Nu],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Eta],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Alpha, .Nu, .Epsilon, .Zeta, .Eta, .Sigma, .Epsilon, .Nu]
  ]
theorem v0_169_pair : verseCount .Greek v0_169 = 59 ∧ verseTotal .Greek v0_169 = 7363 := ⟨rfl, rfl⟩

/-- Romans 7:10 (Pym 54, 4725). -/
def v0_170 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Theta, .Eta],
    [.Mu, .Omicron, .Iota],
    [.Eta],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta],
    [.Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Nu]
  ]
theorem v0_170_pair : verseCount .Greek v0_170 = 54 ∧ verseTotal .Greek v0_170 = 4725 := ⟨rfl, rfl⟩

/-- Romans 7:11 (Pym 70, 5466). -/
def v0_171 : VerseOf .Greek := [
    [.Eta],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Alpha, .Phi, .Omicron, .Rho, .Mu, .Eta, .Nu],
    [.Lambda, .Alpha, .Beta, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Pi, .Alpha, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Epsilon, .Nu]
  ]
theorem v0_171_pair : verseCount .Greek v0_171 = 70 ∧ verseTotal .Greek v0_171 = 5466 := ⟨rfl, rfl⟩

/-- Romans 7:12 (Pym 49, 2831). -/
def v0_172 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Omicron],
    [.Mu, .Epsilon, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta],
    [.Alpha, .Gamma, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Alpha, .Theta, .Eta]
  ]
theorem v0_172_pair : verseCount .Greek v0_172 = 49 ∧ verseTotal .Greek v0_172 = 2831 := ⟨rfl, rfl⟩

/-- Romans 7:13 (Pym 151, 11252). -/
def v0_173 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Eta],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Iota, .Tau, .Omicron],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Eta],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Phi, .Alpha, .Nu, .Eta],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Upsilon],
    [.Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Eta],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omicron, .SigmaFinal],
    [.Eta],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta, .SigmaFinal]
  ]
theorem v0_173_pair : verseCount .Greek v0_173 = 151 ∧ verseTotal .Greek v0_173 = 11252 := ⟨rfl, rfl⟩

/-- Romans 7:14 (Pym 76, 6480). -/
def v0_174 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Pi, .Epsilon, .Pi, .Rho, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Nu]
  ]
theorem v0_174_pair : verseCount .Greek v0_174 = 76 ∧ verseTotal .Greek v0_174 = 6480 := ⟨rfl, rfl⟩

/-- Romans 7:15 (Pym 63, 10375). -/
def v0_175 : VerseOf .Greek := [
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Omicron, .Mu, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omega],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Rho, .Alpha, .Sigma, .Sigma, .Omega],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron],
    [.Mu, .Iota, .Sigma, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Omicron, .Iota, .Omega]
  ]
theorem v0_175_pair : verseCount .Greek v0_175 = 63 ∧ verseTotal .Greek v0_175 = 10375 := ⟨rfl, rfl⟩

/-- Romans 7:16 (Pym 41, 7467). -/
def v0_176 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Omicron, .Iota, .Omega],
    [.Sigma, .Upsilon, .Mu, .Phi, .Eta, .Mu, .Iota],
    [.Tau, .Omega],
    [.Nu, .Omicron, .Mu, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Lambda, .Omicron, .SigmaFinal]
  ]
theorem v0_176_pair : verseCount .Greek v0_176 = 41 ∧ verseTotal .Greek v0_176 = 7467 := ⟨rfl, rfl⟩

/-- Romans 7:17 (Pym 56, 4935). -/
def v0_177 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu, .Iota],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Omicron, .Mu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Eta],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha]
  ]
theorem v0_177_pair : verseCount .Greek v0_177 = 56 ∧ verseTotal .Greek v0_177 = 4935 := ⟨rfl, rfl⟩

/-- Romans 7:18 (Pym 101, 7610). -/
def v0_178 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Mu, .Omicron, .Iota],
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Omicron, .Upsilon]
  ]
theorem v0_178_pair : verseCount .Greek v0_178 = 101 ∧ verseTotal .Greek v0_178 = 7610 := ⟨rfl, rfl⟩

/-- Romans 7:19 (Pym 47, 6710). -/
def v0_179 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Pi, .Omicron, .Iota, .Omega],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Omicron],
    [.Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Rho, .Alpha, .Sigma, .Sigma, .Omega]
  ]
theorem v0_179_pair : verseCount .Greek v0_179 = 47 ∧ verseTotal .Greek v0_179 = 6710 := ⟨rfl, rfl⟩

/-- Romans 7:20 (Pym 70, 7924). -/
def v0_180 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Omicron, .Iota, .Omega],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Omicron, .Mu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Eta],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha]
  ]
theorem v0_180_pair : verseCount .Greek v0_180 = 70 ∧ verseTotal .Greek v0_180 = 7924 := ⟨rfl, rfl⟩

/-- Romans 7:21 (Pym 68, 6366). -/
def v0_181 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Rho, .Iota, .Sigma, .Kappa, .Omega],
    [.Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Lambda, .Omicron, .Nu, .Tau, .Iota],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Epsilon, .Iota, .Tau, .Alpha, .Iota]
  ]
theorem v0_181_pair : verseCount .Greek v0_181 = 68 ∧ verseTotal .Greek v0_181 = 6366 := ⟨rfl, rfl⟩

/-- Romans 7:22 (Pym 43, 7108). -/
def v0_182 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Eta, .Delta, .Omicron, .Mu, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omega],
    [.Nu, .Omicron, .Mu, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu]
  ]
theorem v0_182_pair : verseCount .Greek v0_182 = 43 ∧ verseTotal .Greek v0_182 = 7108 := ⟨rfl, rfl⟩

/-- Romans 7:23 (Pym 127, 17490). -/
def v0_183 : VerseOf .Greek := [
    [.Beta, .Lambda, .Epsilon, .Pi, .Omega],
    [.Delta, .Epsilon],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Lambda, .Epsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Tau, .Iota, .Sigma, .Tau, .Rho, .Alpha, .Tau, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Nu, .Omicron, .Mu, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota, .Chi, .Mu, .Alpha, .Lambda, .Omega, .Tau, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Alpha],
    [.Mu, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Nu, .Omicron, .Mu, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Lambda, .Epsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_183_pair : verseCount .Greek v0_183 = 127 ∧ verseTotal .Greek v0_183 = 17490 := ⟨rfl, rfl⟩

/-- Romans 7:24 (Pym 61, 10828). -/
def v0_184 : VerseOf .Greek := [
    [.Tau, .Alpha, .Lambda, .Alpha, .Iota, .Pi, .Omega, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Rho, .Upsilon, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_184_pair : verseCount .Greek v0_184 = 61 ∧ verseTotal .Greek v0_184 = 10828 := ⟨rfl, rfl⟩

/-- Romans 7:25 (Pym 96, 17016). -/
def v0_185 : VerseOf .Greek := [
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Delta, .Iota, .Alpha],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Alpha, .Rho, .Alpha],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Tau, .Omega],
    [.Mu, .Epsilon, .Nu],
    [.Nu, .Omicron, .Iota],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Omega],
    [.Nu, .Omicron, .Mu, .Omega],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Eta],
    [.Delta, .Epsilon],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Nu, .Omicron, .Mu, .Omega],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_185_pair : verseCount .Greek v0_185 = 96 ∧ verseTotal .Greek v0_185 = 17016 := ⟨rfl, rfl⟩

/-- Romans 8:1 (Pym 37, 4957). -/
def v0_186 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Alpha, .Rho, .Alpha],
    [.Nu, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Rho, .Iota, .Mu, .Alpha],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_186_pair : verseCount .Greek v0_186 = 37 ∧ verseTotal .Greek v0_186 = 4957 := ⟨rfl, rfl⟩

/-- Romans 8:2 (Pym 89, 12957). -/
def v0_187 : VerseOf .Greek := [
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Eta, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Omega, .Sigma, .Epsilon, .Nu],
    [.Sigma, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_187_pair : verseCount .Greek v0_187 = 89 ∧ verseTotal .Greek v0_187 = 12957 := ⟨rfl, rfl⟩

/-- Romans 8:3 (Pym 136, 14097). -/
def v0_188 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Omega],
    [.Eta, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Kappa, .Rho, .Iota, .Nu, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota]
  ]
theorem v0_188_pair : verseCount .Greek v0_188 = 136 ∧ verseTotal .Greek v0_188 = 14097 := ⟨rfl, rfl⟩

/-- Romans 8:4 (Pym 75, 7453). -/
def v0_189 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Tau, .Omicron],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha]
  ]
theorem v0_189_pair : verseCount .Greek v0_189 = 75 ∧ verseTotal .Greek v0_189 = 7453 := ⟨rfl, rfl⟩

/-- Romans 8:5 (Pym 67, 7507). -/
def v0_190 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Phi, .Rho, .Omicron, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_190_pair : verseCount .Greek v0_190 = 67 ∧ verseTotal .Greek v0_190 = 7507 := ⟨rfl, rfl⟩

/-- Romans 8:6 (Pym 63, 7064). -/
def v0_191 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Phi, .Rho, .Omicron, .Nu, .Eta, .Mu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Phi, .Rho, .Omicron, .Nu, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Zeta, .Omega, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta]
  ]
theorem v0_191_pair : verseCount .Greek v0_191 = 63 ∧ verseTotal .Greek v0_191 = 7064 := ⟨rfl, rfl⟩

/-- Romans 8:7 (Pym 79, 11100). -/
def v0_192 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron, .Tau, .Iota],
    [.Tau, .Omicron],
    [.Phi, .Rho, .Omicron, .Nu, .Eta, .Mu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Epsilon, .Chi, .Theta, .Rho, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Nu, .Omicron, .Mu, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Chi],
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Sigma, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota]
  ]
theorem v0_192_pair : verseCount .Greek v0_192 = 79 ∧ verseTotal .Greek v0_192 = 11100 := ⟨rfl, rfl⟩

/-- Romans 8:8 (Pym 35, 3517). -/
def v0_193 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Theta, .Epsilon, .Omega],
    [.Alpha, .Rho, .Epsilon, .Sigma, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_193_pair : verseCount .Greek v0_193 = 35 ∧ verseTotal .Greek v0_193 = 3517 := ⟨rfl, rfl⟩

/-- Romans 8:9 (Pym 106, 12149). -/
def v0_194 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Rho],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_194_pair : verseCount .Greek v0_194 = 106 ∧ verseTotal .Greek v0_194 = 12149 := ⟨rfl, rfl⟩

/-- Romans 8:10 (Pym 70, 6986). -/
def v0_195 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Nu],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Zeta, .Omega, .Eta],
    [.Delta, .Iota, .Alpha],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu]
  ]
theorem v0_195_pair : verseCount .Greek v0_195 = 70 ∧ verseTotal .Greek v0_195 = 6986 := ⟨rfl, rfl⟩

/-- Romans 8:11 (Pym 142, 16828). -/
def v0_196 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Omicron, .Iota, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Zeta, .Omega, .Omicron, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Theta, .Nu, .Eta, .Tau, .Alpha],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Epsilon, .Nu, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_196_pair : verseCount .Greek v0_196 = 142 ∧ verseTotal .Greek v0_196 = 16828 := ⟨rfl, rfl⟩

/-- Romans 8:12 (Pym 51, 5061). -/
def v0_197 : VerseOf .Greek := [
    [.Alpha, .Rho, .Alpha],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon],
    [.Tau, .Eta],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Zeta, .Eta, .Nu]
  ]
theorem v0_197_pair : verseCount .Greek v0_197 = 51 ∧ verseTotal .Greek v0_197 = 5061 := ⟨rfl, rfl⟩

/-- Romans 8:13 (Pym 84, 7819). -/
def v0_198 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Zeta, .Eta, .Tau, .Epsilon],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Theta, .Nu, .Eta, .Sigma, .Kappa, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Alpha, .Xi, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon, .Tau, .Epsilon],
    [.Zeta, .Eta, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_198_pair : verseCount .Greek v0_198 = 84 ∧ verseTotal .Greek v0_198 = 7819 := ⟨rfl, rfl⟩

/-- Romans 8:14 (Pym 44, 4358). -/
def v0_199 : VerseOf .Greek := [
    [.Omicron, .Sigma, .Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_199_pair : verseCount .Greek v0_199 = 44 ∧ verseTotal .Greek v0_199 = 4358 := ⟨rfl, rfl⟩

/-- Romans 8:15 (Pym 86, 6900). -/
def v0_200 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Epsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Omicron, .Beta, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Epsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Upsilon, .Iota, .Omicron, .Theta, .Epsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omega],
    [.Kappa, .Rho, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Alpha, .Beta, .Beta, .Alpha],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho]
  ]
theorem v0_200_pair : verseCount .Greek v0_200 = 86 ∧ verseTotal .Greek v0_200 = 6900 := ⟨rfl, rfl⟩

/-- Romans 8:16 (Pym 54, 7737). -/
def v0_201 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Sigma, .Upsilon, .Mu, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_201_pair : verseCount .Greek v0_201 = 54 ∧ verseTotal .Greek v0_201 = 7737 := ⟨rfl, rfl⟩

/-- Romans 8:17 (Pym 96, 8573). -/
def v0_202 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Omicron, .Iota],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Omicron, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Rho],
    [.Sigma, .Upsilon, .Mu, .Pi, .Alpha, .Sigma, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Delta, .Omicron, .Xi, .Alpha, .Sigma, .Theta, .Omega, .Mu, .Epsilon, .Nu]
  ]
theorem v0_202_pair : verseCount .Greek v0_202 = 96 ∧ verseTotal .Greek v0_202 = 8573 := ⟨rfl, rfl⟩

/-- Romans 8:18 (Pym 85, 7362). -/
def v0_203 : VerseOf .Greek := [
    [.Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Omicron, .Mu, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Xi, .Iota, .Alpha],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Theta, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Phi, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_203_pair : verseCount .Greek v0_203 = 85 ∧ verseTotal .Greek v0_203 = 7362 := ⟨rfl, rfl⟩

/-- Romans 8:19 (Pym 64, 8948). -/
def v0_204 : VerseOf .Greek := [
    [.Eta],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Kappa, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Tau, .Iota, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Psi, .Iota, .Nu],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Iota, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Delta, .Epsilon, .Chi, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_204_pair : verseCount .Greek v0_204 = 64 ∧ verseTotal .Greek v0_204 = 8948 := ⟨rfl, rfl⟩

/-- Romans 8:20 (Pym 66, 7167). -/
def v0_205 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Alpha, .Tau, .Alpha, .Iota, .Omicron, .Tau, .Eta, .Tau, .Iota],
    [.Eta],
    [.Kappa, .Tau, .Iota, .Sigma, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Tau, .Alpha, .Gamma, .Eta],
    [.Omicron, .Upsilon, .Chi],
    [.Epsilon, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Xi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Phi],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Iota]
  ]
theorem v0_205_pair : verseCount .Greek v0_205 = 66 ∧ verseTotal .Greek v0_205 = 7167 := ⟨rfl, rfl⟩

/-- Romans 8:21 (Pym 95, 12189). -/
def v0_206 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Eta],
    [.Kappa, .Tau, .Iota, .Sigma, .Iota, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Omega, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Phi, .Theta, .Omicron, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Iota, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_206_pair : verseCount .Greek v0_206 = 95 ∧ verseTotal .Greek v0_206 = 12189 := ⟨rfl, rfl⟩

/-- Romans 8:22 (Pym 56, 6413). -/
def v0_207 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Eta],
    [.Kappa, .Tau, .Iota, .Sigma, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Sigma, .Tau, .Epsilon, .Nu, .Alpha, .Zeta, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Omega, .Delta, .Iota, .Nu, .Epsilon, .Iota],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Upsilon, .Nu]
  ]
theorem v0_207_pair : verseCount .Greek v0_207 = 56 ∧ verseTotal .Greek v0_207 = 6413 := ⟨rfl, rfl⟩

/-- Romans 8:23 (Pym 132, 16214). -/
def v0_208 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Pi, .Alpha, .Rho, .Chi, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Tau, .Epsilon, .Nu, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Upsilon, .Iota, .Omicron, .Theta, .Epsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Delta, .Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Tau, .Rho, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_208_pair : verseCount .Greek v0_208 = 132 ∧ verseTotal .Greek v0_208 = 16214 := ⟨rfl, rfl⟩

/-- Romans 8:24 (Pym 68, 4635). -/
def v0_209 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Iota],
    [.Epsilon, .Sigma, .Omega, .Theta, .Eta, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Lambda, .Pi, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Mu, .Epsilon, .Nu, .Eta],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Lambda, .Pi, .Iota, .SigmaFinal],
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Lambda, .Pi, .Iota, .Zeta, .Epsilon, .Iota]
  ]
theorem v0_209_pair : verseCount .Greek v0_209 = 68 ∧ verseTotal .Greek v0_209 = 4635 := ⟨rfl, rfl⟩

/-- Romans 8:25 (Pym 46, 2915). -/
def v0_210 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Omicron, .Upsilon],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Lambda, .Pi, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Delta, .Iota],
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Delta, .Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Theta, .Alpha]
  ]
theorem v0_210_pair : verseCount .Greek v0_210 = 46 ∧ verseTotal .Greek v0_210 = 2915 := ⟨rfl, rfl⟩

/-- Romans 8:26 (Pym 136, 15285). -/
def v0_211 : VerseOf .Greek := [
    [.Omega, .Sigma, .Alpha, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Nu, .Tau, .Iota, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .Alpha],
    [.Eta, .Mu, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Xi, .Omega, .Mu, .Epsilon, .Theta, .Alpha],
    [.Kappa, .Alpha, .Theta, .Omicron],
    [.Delta, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Epsilon, .Nu, .Tau, .Upsilon, .Gamma, .Chi, .Alpha, .Nu, .Epsilon, .Iota],
    [.Sigma, .Tau, .Epsilon, .Nu, .Alpha, .Gamma, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Alpha, .Lambda, .Eta, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_211_pair : verseCount .Greek v0_211 = 136 ∧ verseTotal .Greek v0_211 = 15285 := ⟨rfl, rfl⟩

/-- Romans 8:27 (Pym 78, 9535). -/
def v0_212 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Rho, .Alpha, .Upsilon, .Nu, .Omega, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Iota, .Delta, .Epsilon, .Nu],
    [.Tau, .Iota],
    [.Tau, .Omicron],
    [.Phi, .Rho, .Omicron, .Nu, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Epsilon, .Nu, .Tau, .Upsilon, .Gamma, .Chi, .Alpha, .Nu, .Epsilon, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu]
  ]
theorem v0_212_pair : verseCount .Greek v0_212 = 78 ∧ verseTotal .Greek v0_212 = 9535 := ⟨rfl, rfl⟩

/-- Romans 8:28 (Pym 80, 7146). -/
def v0_213 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Sigma, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Rho, .Gamma, .Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Theta, .Epsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Lambda, .Eta, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_213_pair : verseCount .Greek v0_213 = 80 ∧ verseTotal .Greek v0_213 = 7146 := ⟨rfl, rfl⟩

/-- Romans 8:29 (Pym 99, 14085). -/
def v0_214 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Epsilon, .Gamma, .Nu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Omega, .Rho, .Iota, .Sigma, .Epsilon, .Nu],
    [.Sigma, .Upsilon, .Mu, .Mu, .Omicron, .Rho, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Kappa, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Tau, .Omicron, .Kappa, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_214_pair : verseCount .Greek v0_214 = 99 ∧ verseTotal .Greek v0_214 = 14085 := ⟨rfl, rfl⟩

/-- Romans 8:30 (Pym 99, 12024). -/
def v0_215 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .Omega, .Rho, .Iota, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Sigma, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omicron, .Xi, .Alpha, .Sigma, .Epsilon, .Nu]
  ]
theorem v0_215_pair : verseCount .Greek v0_215 = 99 ∧ verseTotal .Greek v0_215 = 12024 := ⟨rfl, rfl⟩

/-- Romans 8:31 (Pym 46, 6242). -/
def v0_216 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Eta, .Mu, .Omega, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Theta],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_216_pair : verseCount .Greek v0_216 = 46 ∧ verseTotal .Greek v0_216 = 6242 := ⟨rfl, rfl⟩

/-- Romans 8:32 (Pym 96, 15125). -/
def v0_217 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Gamma, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Delta, .Iota, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Phi, .Epsilon, .Iota, .Sigma, .Alpha, .Tau, .Omicron],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Eta, .Mu, .Omega, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Eta, .Mu, .Iota, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_217_pair : verseCount .Greek v0_217 = 96 ∧ verseTotal .Greek v0_217 = 15125 := ⟨rfl, rfl⟩

/-- Romans 8:33 (Pym 40, 4074). -/
def v0_218 : VerseOf .Greek := [
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Gamma, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Kappa, .Tau, .Omega, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Nu]
  ]
theorem v0_218_pair : verseCount .Greek v0_218 = 40 ∧ verseTotal .Greek v0_218 = 4074 := ⟨rfl, rfl⟩

/-- Romans 8:34 (Pym 93, 10573). -/
def v0_219 : VerseOf .Greek := [
    [.Tau, .Iota, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Omega, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Omega, .Nu],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Delta, .Epsilon, .Xi, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Tau, .Upsilon, .Gamma, .Chi, .Alpha, .Nu, .Epsilon, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_219_pair : verseCount .Greek v0_219 = 93 ∧ verseTotal .Greek v0_219 = 10573 := ⟨rfl, rfl⟩

/-- Romans 8:35 (Pym 93, 13134). -/
def v0_220 : VerseOf .Greek := [
    [.Tau, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Chi, .Omega, .Rho, .Iota, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Theta, .Lambda, .Iota, .Psi, .Iota, .SigmaFinal],
    [.Eta],
    [.Sigma, .Tau, .Epsilon, .Nu, .Omicron, .Chi, .Omega, .Rho, .Iota, .Alpha],
    [.Eta],
    [.Delta, .Iota, .Omega, .Gamma, .Mu, .Omicron, .SigmaFinal],
    [.Eta],
    [.Lambda, .Iota, .Mu, .Omicron, .SigmaFinal],
    [.Eta],
    [.Gamma, .Upsilon, .Mu, .Nu, .Omicron, .Tau, .Eta, .SigmaFinal],
    [.Eta],
    [.Kappa, .Iota, .Nu, .Delta, .Upsilon, .Nu, .Omicron, .SigmaFinal],
    [.Eta],
    [.Mu, .Alpha, .Chi, .Alpha, .Iota, .Rho, .Alpha]
  ]
theorem v0_220_pair : verseCount .Greek v0_220 = 93 ∧ verseTotal .Greek v0_220 = 13134 := ⟨rfl, rfl⟩

/-- Romans 8:36 (Pym 76, 7220). -/
def v0_221 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Epsilon, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon, .Mu, .Epsilon, .Theta, .Alpha],
    [.Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Epsilon, .Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Theta, .Eta, .Mu, .Epsilon, .Nu],
    [.Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Alpha],
    [.Sigma, .Phi, .Alpha, .Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_221_pair : verseCount .Greek v0_221 = 76 ∧ verseTotal .Greek v0_221 = 7220 := ⟨rfl, rfl⟩

/-- Romans 8:37 (Pym 49, 5315). -/
def v0_222 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Nu, .Iota, .Kappa, .Omega, .Mu, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_222_pair : verseCount .Greek v0_222 = 49 ∧ verseTotal .Greek v0_222 = 5315 := ⟨rfl, rfl⟩

/-- Romans 8:38 (Pym 89, 11517). -/
def v0_223 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Pi, .Epsilon, .Iota, .Sigma, .Mu, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Zeta, .Omega, .Eta],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Alpha, .Rho, .Chi, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu, .Epsilon, .Sigma, .Tau, .Omega, .Tau, .Alpha],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Alpha],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_223_pair : verseCount .Greek v0_223 = 89 ∧ verseTotal .Greek v0_223 = 11517 := ⟨rfl, rfl⟩

/-- Romans 8:39 (Pym 102, 17952). -/
def v0_224 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Upsilon, .Psi, .Omega, .Mu, .Alpha],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Beta, .Alpha, .Theta, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Kappa, .Tau, .Iota, .Sigma, .Iota, .SigmaFinal],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Alpha],
    [.Delta, .Upsilon, .Nu, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Chi, .Omega, .Rho, .Iota, .Sigma, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_224_pair : verseCount .Greek v0_224 = 102 ∧ verseTotal .Greek v0_224 = 17952 := ⟨rfl, rfl⟩

/-- Romans 9:1 (Pym 78, 11951). -/
def v0_225 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Omicron, .Upsilon],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Mu, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Mu, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Delta, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Gamma, .Iota, .Omega]
  ]
theorem v0_225_pair : verseCount .Greek v0_225 = 78 ∧ verseTotal .Greek v0_225 = 11951 := ⟨rfl, rfl⟩

/-- Romans 9:2 (Pym 51, 3898). -/
def v0_226 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Lambda, .Upsilon, .Pi, .Eta],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Delta, .Iota, .Alpha, .Lambda, .Epsilon, .Iota, .Pi, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Delta, .Upsilon, .Nu, .Eta],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_226_pair : verseCount .Greek v0_226 = 51 ∧ verseTotal .Greek v0_226 = 3898 := ⟨rfl, rfl⟩

/-- Romans 9:3 (Pym 83, 13293). -/
def v0_227 : VerseOf .Greek := [
    [.Eta, .Upsilon, .Chi, .Omicron, .Mu, .Eta, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Nu, .Alpha, .Theta, .Epsilon, .Mu, .Alpha],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Upsilon, .Gamma, .Gamma, .Epsilon, .Nu, .Omega, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha]
  ]
theorem v0_227_pair : verseCount .Greek v0_227 = 83 ∧ verseTotal .Greek v0_227 = 13293 := ⟨rfl, rfl⟩

/-- Romans 9:4 (Pym 93, 4602). -/
def v0_228 : VerseOf .Greek := [
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda, .Iota, .Tau, .Alpha, .Iota],
    [.Omega, .Nu],
    [.Eta],
    [.Upsilon, .Iota, .Omicron, .Theta, .Epsilon, .Sigma, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Nu, .Omicron, .Mu, .Omicron, .Theta, .Epsilon, .Sigma, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Lambda, .Alpha, .Tau, .Rho, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .Iota]
  ]
theorem v0_228_pair : verseCount .Greek v0_228 = 93 ∧ verseTotal .Greek v0_228 = 4602 := ⟨rfl, rfl⟩

/-- Romans 9:5 (Pym 79, 11143). -/
def v0_229 : VerseOf .Greek := [
    [.Omega, .Nu],
    [.Omicron, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi],
    [.Omega, .Nu],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Omicron],
    [.Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Alpha, .Mu, .Eta, .Nu]
  ]
theorem v0_229_pair : verseCount .Greek v0_229 = 79 ∧ verseTotal .Greek v0_229 = 11143 := ⟨rfl, rfl⟩

/-- Romans 9:6 (Pym 67, 7624). -/
def v0_230 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Chi],
    [.Omicron, .Iota, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa, .Pi, .Epsilon, .Pi, .Tau, .Omega, .Kappa, .Epsilon, .Nu],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Epsilon, .Xi],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda]
  ]
theorem v0_230_pair : verseCount .Greek v0_230 = 67 ∧ verseTotal .Greek v0_230 = 7624 := ⟨rfl, rfl⟩

/-- Romans 9:7 (Pym 63, 4357). -/
def v0_231 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Nu],
    [.Iota, .Sigma, .Alpha, .Alpha, .Kappa],
    [.Kappa, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha]
  ]
theorem v0_231_pair : verseCount .Greek v0_231 = 63 ∧ verseTotal .Greek v0_231 = 4357 := ⟨rfl, rfl⟩

/-- Romans 9:8 (Pym 86, 9175). -/
def v0_232 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha]
  ]
theorem v0_232_pair : verseCount .Greek v0_232 = 86 ∧ verseTotal .Greek v0_232 = 9175 := ⟨rfl, rfl⟩

/-- Romans 9:9 (Pym 71, 6806). -/
def v0_233 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Sigma, .Alpha, .Rho, .Rho, .Alpha],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal]
  ]
theorem v0_233_pair : verseCount .Greek v0_233 = 71 ∧ verseTotal .Greek v0_233 = 6806 := ⟨rfl, rfl⟩

/-- Romans 9:10 (Pym 59, 5780). -/
def v0_234 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Rho, .Epsilon, .Beta, .Epsilon, .Kappa, .Kappa, .Alpha],
    [.Epsilon, .Xi],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Omicron, .Iota, .Tau, .Eta, .Nu],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Iota, .Sigma, .Alpha, .Alpha, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_234_pair : verseCount .Greek v0_234 = 59 ∧ verseTotal .Greek v0_234 = 5780 := ⟨rfl, rfl⟩

/-- Romans 9:11 (Pym 79, 7971). -/
def v0_235 : VerseOf .Greek := [
    [.Mu, .Eta, .Pi, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Gamma, .Epsilon, .Nu, .Nu, .Eta, .Theta, .Epsilon, .Nu, .Tau, .Omega, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Pi, .Rho, .Alpha, .Xi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Iota],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Eta],
    [.Phi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Eta],
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Kappa, .Lambda, .Omicron, .Gamma, .Eta, .Nu],
    [.Pi, .Rho, .Omicron, .Theta, .Epsilon, .Sigma, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Nu, .Eta]
  ]
theorem v0_235_pair : verseCount .Greek v0_235 = 79 ∧ verseTotal .Greek v0_235 = 7971 := ⟨rfl, rfl⟩

/-- Romans 9:12 (Pym 66, 8598). -/
def v0_236 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Xi],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Rho, .Rho, .Epsilon, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omega, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Epsilon, .Lambda, .Alpha, .Sigma, .Sigma, .Omicron, .Nu, .Iota]
  ]
theorem v0_236_pair : verseCount .Greek v0_236 = 66 ∧ verseTotal .Greek v0_236 = 8598 := ⟨rfl, rfl⟩

/-- Romans 9:13 (Pym 45, 4589). -/
def v0_237 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Eta, .Sigma, .Alpha, .Upsilon],
    [.Epsilon, .Mu, .Iota, .Sigma, .Eta, .Sigma, .Alpha]
  ]
theorem v0_237_pair : verseCount .Greek v0_237 = 45 ∧ verseTotal .Greek v0_237 = 4589 := ⟨rfl, rfl⟩

/-- Romans 9:14 (Pym 38, 4246). -/
def v0_238 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Mu, .Eta],
    [.Alpha, .Delta, .Iota, .Kappa, .Iota, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Mu, .Eta],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Iota, .Tau, .Omicron]
  ]
theorem v0_238_pair : verseCount .Greek v0_238 = 38 ∧ verseTotal .Greek v0_238 = 4246 := ⟨rfl, rfl⟩

/-- Romans 9:15 (Pym 53, 7801). -/
def v0_239 : VerseOf .Greek := [
    [.Tau, .Omega],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Sigma, .Omega],
    [.Omicron, .Nu],
    [.Alpha, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota, .Kappa, .Tau, .Iota, .Rho, .Eta, .Sigma, .Omega],
    [.Omicron, .Nu],
    [.Alpha, .Nu],
    [.Omicron, .Iota, .Kappa, .Tau, .Iota, .Rho, .Omega]
  ]
theorem v0_239_pair : verseCount .Greek v0_239 = 53 ∧ verseTotal .Greek v0_239 = 7801 := ⟨rfl, rfl⟩

/-- Romans 9:16 (Pym 54, 8316). -/
def v0_240 : VerseOf .Greek := [
    [.Alpha, .Rho, .Alpha],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Tau, .Rho, .Epsilon, .Chi, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Epsilon, .Omega, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_240_pair : verseCount .Greek v0_240 = 54 ∧ verseTotal .Greek v0_240 = 8316 := ⟨rfl, rfl⟩

/-- Romans 9:17 (Pym 113, 13094). -/
def v0_241 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Eta],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Tau, .Omega],
    [.Phi, .Alpha, .Rho, .Alpha, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Xi, .Eta, .Gamma, .Epsilon, .Iota, .Rho, .Alpha],
    [.Sigma, .Epsilon],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Nu, .Delta, .Epsilon, .Iota, .Xi, .Omega, .Mu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Tau, .Eta, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Eta],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Tau, .Eta],
    [.Gamma, .Eta]
  ]
theorem v0_241_pair : verseCount .Greek v0_241 = 113 ∧ verseTotal .Greek v0_241 = 13094 := ⟨rfl, rfl⟩

/-- Romans 9:18 (Pym 36, 1867). -/
def v0_242 : VerseOf .Greek := [
    [.Alpha, .Rho, .Alpha],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Nu],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Epsilon, .Iota],
    [.Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Sigma, .Kappa, .Lambda, .Eta, .Rho, .Upsilon, .Nu, .Epsilon, .Iota]
  ]
theorem v0_242_pair : verseCount .Greek v0_242 = 36 ∧ verseTotal .Greek v0_242 = 1867 := ⟨rfl, rfl⟩

/-- Romans 9:19 (Pym 59, 7400). -/
def v0_243 : VerseOf .Greek := [
    [.Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Tau, .Iota],
    [.Mu, .Epsilon, .Mu, .Phi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Nu]
  ]
theorem v0_243_pair : verseCount .Greek v0_243 = 59 ∧ verseTotal .Greek v0_243 = 7400 := ⟨rfl, rfl⟩

/-- Romans 9:20 (Pym 86, 12055). -/
def v0_244 : VerseOf .Greek := [
    [.Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Epsilon],
    [.Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .Nu, .Gamma, .Epsilon],
    [.Sigma, .Upsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Alpha, .Nu, .Tau, .Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Mu, .Eta],
    [.Epsilon, .Rho, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Alpha, .Sigma, .Mu, .Alpha],
    [.Tau, .Omega],
    [.Pi, .Lambda, .Alpha, .Sigma, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Iota],
    [.Mu, .Epsilon],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal]
  ]
theorem v0_244_pair : verseCount .Greek v0_244 = 86 ∧ verseTotal .Greek v0_244 = 12055 := ⟨rfl, rfl⟩

/-- Romans 9:21 (Pym 90, 10459). -/
def v0_245 : VerseOf .Greek := [
    [.Eta],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Omicron],
    [.Kappa, .Epsilon, .Rho, .Alpha, .Mu, .Epsilon, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Eta, .Lambda, .Omicron, .Upsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Phi, .Upsilon, .Rho, .Alpha, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Omicron],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Iota, .Mu, .Eta, .Nu],
    [.Sigma, .Kappa, .Epsilon, .Upsilon, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Tau, .Iota, .Mu, .Iota, .Alpha, .Nu]
  ]
theorem v0_245_pair : verseCount .Greek v0_245 = 90 ∧ verseTotal .Greek v0_245 = 10459 := ⟨rfl, rfl⟩

/-- Romans 9:22 (Pym 115, 10183). -/
def v0_246 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Lambda, .Omega, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu, .Delta, .Epsilon, .Iota, .Xi, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Rho, .Gamma, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Nu, .Omega, .Rho, .Iota, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Nu, .Epsilon, .Gamma, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Iota, .Alpha],
    [.Sigma, .Kappa, .Epsilon, .Upsilon, .Eta],
    [.Omicron, .Rho, .Gamma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Eta, .Rho, .Tau, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omega, .Lambda, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v0_246_pair : verseCount .Greek v0_246 = 115 ∧ verseTotal .Greek v0_246 = 10183 := ⟨rfl, rfl⟩

/-- Romans 9:23 (Pym 71, 7477). -/
def v0_247 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Gamma, .Nu, .Omega, .Rho, .Iota, .Sigma, .Eta],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Sigma, .Kappa, .Epsilon, .Upsilon, .Eta],
    [.Epsilon, .Lambda, .Epsilon, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha],
    [.Pi, .Rho, .Omicron, .Eta, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu]
  ]
theorem v0_247_pair : verseCount .Greek v0_247 = 71 ∧ verseTotal .Greek v0_247 = 7477 := ⟨rfl, rfl⟩

/-- Romans 9:24 (Pym 49, 4498). -/
def v0_248 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Epsilon, .Xi],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu]
  ]
theorem v0_248_pair : verseCount .Greek v0_248 = 49 ∧ verseTotal .Greek v0_248 = 4498 := ⟨rfl, rfl⟩

/-- Romans 9:25 (Pym 72, 7905). -/
def v0_249 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omega, .Sigma, .Eta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Mu, .Epsilon, .Nu, .Eta, .Nu]
  ]
theorem v0_249_pair : verseCount .Greek v0_249 = 72 ∧ verseTotal .Greek v0_249 = 7905 := ⟨rfl, rfl⟩

/-- Romans 9:26 (Pym 73, 9713). -/
def v0_250 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Tau, .Omicron, .Pi, .Omega],
    [.Omicron, .Upsilon],
    [.Epsilon, .Rho, .Rho, .Epsilon, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Kappa, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Zeta, .Omega, .Nu, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_250_pair : verseCount .Greek v0_250 = 73 ∧ verseTotal .Greek v0_250 = 9713 := ⟨rfl, rfl⟩

/-- Romans 9:27 (Pym 91, 10694). -/
def v0_251 : VerseOf .Greek := [
    [.Eta, .Sigma, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Rho, .Alpha, .Zeta, .Epsilon, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Epsilon, .Alpha, .Nu],
    [.Eta],
    [.Omicron],
    [.Alpha, .Rho, .Iota, .Theta, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Iota, .Omega, .Nu],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Omega, .SigmaFinal],
    [.Eta],
    [.Alpha, .Mu, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Tau, .Omicron],
    [.Upsilon, .Pi, .Omicron, .Lambda, .Epsilon, .Iota, .Mu, .Mu, .Alpha],
    [.Sigma, .Omega, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_251_pair : verseCount .Greek v0_251 = 91 ∧ verseTotal .Greek v0_251 = 10694 := ⟨rfl, rfl⟩

/-- Romans 9:28 (Pym 50, 6085). -/
def v0_252 : VerseOf .Greek := [
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Sigma, .Upsilon, .Nu, .Tau, .Epsilon, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Tau, .Epsilon, .Mu, .Nu, .Omega, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_252_pair : verseCount .Greek v0_252 = 50 ∧ verseTotal .Greek v0_252 = 6085 := ⟨rfl, rfl⟩

/-- Romans 9:29 (Pym 105, 9765). -/
def v0_253 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Epsilon, .Iota, .Rho, .Eta, .Kappa, .Epsilon, .Nu],
    [.Eta, .Sigma, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Sigma, .Alpha, .Beta, .Alpha, .Omega, .Theta],
    [.Epsilon, .Gamma, .Kappa, .Alpha, .Tau, .Epsilon, .Lambda, .Iota, .Pi, .Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha],
    [.Omega, .SigmaFinal],
    [.Sigma, .Omicron, .Delta, .Omicron, .Mu, .Alpha],
    [.Alpha, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Gamma, .Omicron, .Mu, .Omicron, .Rho, .Rho, .Alpha],
    [.Alpha, .Nu],
    [.Omega, .Mu, .Omicron, .Iota, .Omega, .Theta, .Eta, .Mu, .Epsilon, .Nu]
  ]
theorem v0_253_pair : verseCount .Greek v0_253 = 105 ∧ verseTotal .Greek v0_253 = 9765 := ⟨rfl, rfl⟩

/-- Romans 9:30 (Pym 87, 8426). -/
def v0_254 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Tau, .Alpha],
    [.Mu, .Eta],
    [.Delta, .Iota, .Omega, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Kappa],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_254_pair : verseCount .Greek v0_254 = 87 ∧ verseTotal .Greek v0_254 = 8426 := ⟨rfl, rfl⟩

/-- Romans 9:31 (Pym 48, 5050). -/
def v0_255 : VerseOf .Greek := [
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Omega, .Kappa, .Omega, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Phi, .Theta, .Alpha, .Sigma, .Epsilon, .Nu]
  ]
theorem v0_255_pair : verseCount .Greek v0_255 = 48 ∧ verseTotal .Greek v0_255 = 5050 := ⟨rfl, rfl⟩

/-- Romans 9:32 (Pym 63, 10105). -/
def v0_256 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Kappa],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Kappa, .Omicron, .Psi, .Alpha, .Nu],
    [.Tau, .Omega],
    [.Lambda, .Iota, .Theta, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Omicron, .Mu, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_256_pair : verseCount .Greek v0_256 = 63 ∧ verseTotal .Greek v0_256 = 10105 := ⟨rfl, rfl⟩

/-- Romans 9:33 (Pym 101, 12329). -/
def v0_257 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Tau, .Iota, .Theta, .Eta, .Mu, .Iota],
    [.Epsilon, .Nu],
    [.Sigma, .Iota, .Omega, .Nu],
    [.Lambda, .Iota, .Theta, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Omicron, .Mu, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Tau, .Rho, .Alpha, .Nu],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_257_pair : verseCount .Greek v0_257 = 101 ∧ verseTotal .Greek v0_257 = 12329 := ⟨rfl, rfl⟩

/-- Romans 10:1 (Pym 73, 7620). -/
def v0_258 : VerseOf .Greek := [
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Eta],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Mu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Delta, .Epsilon, .Eta, .Sigma, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .Nu]
  ]
theorem v0_258_pair : verseCount .Greek v0_258 = 73 ∧ verseTotal .Greek v0_258 = 7620 := ⟨rfl, rfl⟩

/-- Romans 10:2 (Pym 52, 7250). -/
def v0_259 : VerseOf .Greek := [
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Zeta, .Eta, .Lambda, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_259_pair : verseCount .Greek v0_259 = 52 ∧ verseTotal .Greek v0_259 = 7250 := ⟨rfl, rfl⟩

/-- Romans 10:3 (Pym 92, 10664). -/
def v0_260 : VerseOf .Greek := [
    [.Alpha, .Gamma, .Nu, .Omicron, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Iota, .Delta, .Iota, .Alpha, .Nu],
    [.Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Tau, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Chi],
    [.Upsilon, .Pi, .Epsilon, .Tau, .Alpha, .Gamma, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_260_pair : verseCount .Greek v0_260 = 92 ∧ verseTotal .Greek v0_260 = 10664 := ⟨rfl, rfl⟩

/-- Romans 10:4 (Pym 51, 6823). -/
def v0_261 : VerseOf .Greek := [
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omega],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Iota]
  ]
theorem v0_261_pair : verseCount .Greek v0_261 = 51 ∧ verseTotal .Greek v0_261 = 6823 := ⟨rfl, rfl⟩

/-- Romans 10:5 (Pym 74, 8959). -/
def v0_262 : VerseOf .Greek := [
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Gamma, .Rho, .Alpha, .Phi, .Epsilon, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Eta, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Omicron],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Zeta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta]
  ]
theorem v0_262_pair : verseCount .Greek v0_262 = 74 ∧ verseTotal .Greek v0_262 = 8959 := ⟨rfl, rfl⟩

/-- Romans 10:6 (Pym 104, 11576). -/
def v0_263 : VerseOf .Greek := [
    [.Eta],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .Pi, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Beta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Gamma, .Alpha, .Gamma, .Epsilon, .Iota, .Nu]
  ]
theorem v0_263_pair : verseCount .Greek v0_263 = 104 ∧ verseTotal .Greek v0_263 = 11576 := ⟨rfl, rfl⟩

/-- Romans 10:7 (Pym 61, 7001). -/
def v0_264 : VerseOf .Greek := [
    [.Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Beta, .Upsilon, .Sigma, .Sigma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Gamma, .Alpha, .Gamma, .Epsilon, .Iota, .Nu]
  ]
theorem v0_264_pair : verseCount .Greek v0_264 = 61 ∧ verseTotal .Greek v0_264 = 7001 := ⟨rfl, rfl⟩

/-- Romans 10:8 (Pym 96, 12156). -/
def v0_265 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Rho, .Eta, .Mu, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Rho, .Eta, .Mu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Omicron, .Mu, .Epsilon, .Nu]
  ]
theorem v0_265_pair : verseCount .Greek v0_265 = 96 ∧ verseTotal .Greek v0_265 = 12156 := ⟨rfl, rfl⟩

/-- Romans 10:9 (Pym 101, 11883). -/
def v0_266 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Eta, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Sigma, .Omega, .Theta, .Eta, .Sigma, .Eta]
  ]
theorem v0_266_pair : verseCount .Greek v0_266 = 101 ∧ verseTotal .Greek v0_266 = 11883 := ⟨rfl, rfl⟩

/-- Romans 10:10 (Pym 64, 5812). -/
def v0_267 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Delta, .Epsilon],
    [.Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .Nu]
  ]
theorem v0_267_pair : verseCount .Greek v0_267 = 64 ∧ verseTotal .Greek v0_267 = 5812 := ⟨rfl, rfl⟩

/-- Romans 10:11 (Pym 50, 7144). -/
def v0_268 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Eta],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_268_pair : verseCount .Greek v0_268 = 50 ∧ verseTotal .Greek v0_268 = 7144 := ⟨rfl, rfl⟩

/-- Romans 10:12 (Pym 98, 12431). -/
def v0_269 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Delta, .Iota, .Alpha, .Sigma, .Tau, .Omicron, .Lambda, .Eta],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_269_pair : verseCount .Greek v0_269 = 98 ∧ verseTotal .Greek v0_269 = 12431 := ⟨rfl, rfl⟩

/-- Romans 10:13 (Pym 44, 4510). -/
def v0_270 : VerseOf .Greek := [
    [.Pi, .Alpha, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Nu],
    [.Epsilon, .Pi, .Iota, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Eta, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_270_pair : verseCount .Greek v0_270 = 44 ∧ verseTotal .Greek v0_270 = 4510 := ⟨rfl, rfl⟩

/-- Romans 10:14 (Pym 95, 16409). -/
def v0_271 : VerseOf .Greek := [
    [.Pi, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Pi, .Iota, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Pi, .Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Pi, .Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_271_pair : verseCount .Greek v0_271 = 95 ∧ verseTotal .Greek v0_271 = 16409 := ⟨rfl, rfl⟩

/-- Romans 10:15 (Pym 84, 11491). -/
def v0_272 : VerseOf .Greek := [
    [.Pi, .Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Eta, .Rho, .Upsilon, .Xi, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Alpha, .Lambda, .Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Omega, .Rho, .Alpha, .Iota, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Omicron, .Delta, .Epsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Alpha, .Gamma, .Alpha, .Theta, .Alpha]
  ]
theorem v0_272_pair : verseCount .Greek v0_272 = 84 ∧ verseTotal .Greek v0_272 = 11491 := ⟨rfl, rfl⟩

/-- Romans 10:16 (Pym 73, 8935). -/
def v0_273 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omega],
    [.Eta, .Sigma, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Kappa, .Omicron, .Eta],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_273_pair : verseCount .Greek v0_273 = 73 ∧ verseTotal .Greek v0_273 = 8935 := ⟨rfl, rfl⟩

/-- Romans 10:17 (Pym 41, 3804). -/
def v0_274 : VerseOf .Greek := [
    [.Alpha, .Rho, .Alpha],
    [.Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Alpha, .Kappa, .Omicron, .Eta, .SigmaFinal],
    [.Eta],
    [.Delta, .Epsilon],
    [.Alpha, .Kappa, .Omicron, .Eta],
    [.Delta, .Iota, .Alpha],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_274_pair : verseCount .Greek v0_274 = 41 ∧ verseTotal .Greek v0_274 = 3804 := ⟨rfl, rfl⟩

/-- Romans 10:18 (Pym 102, 11136). -/
def v0_275 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Mu, .Eta],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .Nu, .Gamma, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron],
    [.Phi, .Theta, .Omicron, .Gamma, .Gamma, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Rho, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Tau, .Alpha],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_275_pair : verseCount .Greek v0_275 = 102 ∧ verseTotal .Greek v0_275 = 11136 := ⟨rfl, rfl⟩

/-- Romans 10:19 (Pym 93, 13751). -/
def v0_276 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Mu, .Eta],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Nu, .Omega],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Pi, .Alpha, .Rho, .Alpha, .Zeta, .Eta, .Lambda, .Omega, .Sigma, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Iota],
    [.Epsilon, .Pi],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Iota],
    [.Alpha, .Sigma, .Upsilon, .Nu, .Epsilon, .Tau, .Omega],
    [.Pi, .Alpha, .Rho, .Omicron, .Rho, .Gamma, .Iota, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_276_pair : verseCount .Greek v0_276 = 93 ∧ verseTotal .Greek v0_276 = 13751 := ⟨rfl, rfl⟩

/-- Romans 10:20 (Pym 84, 7523). -/
def v0_277 : VerseOf .Greek := [
    [.Eta, .Sigma, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Tau, .Omicron, .Lambda, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Theta, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Mu, .Eta],
    [.Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Mu, .Phi, .Alpha, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Eta, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Mu, .Eta],
    [.Epsilon, .Pi, .Epsilon, .Rho, .Omega, .Tau, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_277_pair : verseCount .Greek v0_277 = 84 ∧ verseTotal .Greek v0_277 = 7523 := ⟨rfl, rfl⟩

/-- Romans 10:21 (Pym 86, 6963). -/
def v0_278 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Pi, .Epsilon, .Tau, .Alpha, .Sigma, .Alpha],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Alpha, .Pi, .Epsilon, .Iota, .Theta, .Omicron, .Upsilon, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Tau, .Iota, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Alpha]
  ]
theorem v0_278_pair : verseCount .Greek v0_278 = 86 ∧ verseTotal .Greek v0_278 = 6963 := ⟨rfl, rfl⟩

/-- Romans 11:1 (Pym 95, 9857). -/
def v0_279 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Omicron, .Upsilon, .Nu],
    [.Mu, .Eta],
    [.Alpha, .Pi, .Omega, .Sigma, .Alpha, .Tau, .Omicron],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Iota, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Gamma, .Omega],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda, .Iota, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Epsilon, .Kappa],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Phi, .Upsilon, .Lambda, .Eta, .SigmaFinal],
    [.Beta, .Epsilon, .Nu, .Iota, .Alpha, .Mu, .Iota, .Nu]
  ]
theorem v0_279_pair : verseCount .Greek v0_279 = 95 ∧ verseTotal .Greek v0_279 = 9857 := ⟨rfl, rfl⟩

/-- Romans 11:2 (Pym 95, 13020). -/
def v0_280 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Pi, .Omega, .Sigma, .Alpha, .Tau, .Omicron],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Epsilon, .Gamma, .Nu, .Omega],
    [.Eta],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Eta, .Lambda, .Iota, .Alpha],
    [.Tau, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Eta],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Upsilon, .Gamma, .Chi, .Alpha, .Nu, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda]
  ]
theorem v0_280_pair : verseCount .Greek v0_280 = 95 ∧ verseTotal .Greek v0_280 = 13020 := ⟨rfl, rfl⟩

/-- Romans 11:3 (Pym 97, 13517). -/
def v0_281 : VerseOf .Greek := [
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .Nu],
    [.Tau, .Alpha],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Sigma, .Tau, .Eta, .Rho, .Iota, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Kappa, .Alpha, .Psi, .Alpha, .Nu],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Upsilon, .Pi, .Epsilon, .Lambda, .Epsilon, .Iota, .Phi, .Theta, .Eta, .Nu],
    [.Mu, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_281_pair : verseCount .Greek v0_281 = 97 ∧ verseTotal .Greek v0_281 = 13517 := ⟨rfl, rfl⟩

/-- Romans 11:4 (Pym 89, 10786). -/
def v0_282 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Chi, .Rho, .Eta, .Mu, .Alpha, .Tau, .Iota, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Lambda, .Iota, .Pi, .Omicron, .Nu],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Pi, .Tau, .Alpha, .Kappa, .Iota, .Sigma, .Chi, .Iota, .Lambda, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha, .SigmaFinal],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Kappa, .Alpha, .Mu, .Psi, .Alpha, .Nu],
    [.Gamma, .Omicron, .Nu, .Upsilon],
    [.Tau, .Eta],
    [.Beta, .Alpha, .Alpha, .Lambda]
  ]
theorem v0_282_pair : verseCount .Greek v0_282 = 89 ∧ verseTotal .Greek v0_282 = 10786 := ⟨rfl, rfl⟩

/-- Romans 11:5 (Pym 53, 7007). -/
def v0_283 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Nu, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota, .Rho, .Omega],
    [.Lambda, .Epsilon, .Iota, .Mu, .Mu, .Alpha],
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Kappa, .Lambda, .Omicron, .Gamma, .Eta, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu]
  ]
theorem v0_283_pair : verseCount .Greek v0_283 = 53 ∧ verseTotal .Greek v0_283 = 7007 := ⟨rfl, rfl⟩

/-- Romans 11:6 (Pym 51, 5987). -/
def v0_284 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Epsilon, .Xi],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Iota],
    [.Eta],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Gamma, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal]
  ]
theorem v0_284_pair : verseCount .Greek v0_284 = 51 ∧ verseTotal .Greek v0_284 = 5987 := ⟨rfl, rfl⟩

/-- Romans 11:7 (Pym 73, 8759). -/
def v0_285 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron],
    [.Epsilon, .Pi, .Iota, .Zeta, .Eta, .Tau, .Epsilon, .Iota],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Upsilon, .Chi, .Epsilon, .Nu],
    [.Eta],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa, .Lambda, .Omicron, .Gamma, .Eta],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Upsilon, .Chi, .Epsilon, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Iota],
    [.Epsilon, .Pi, .Omega, .Rho, .Omega, .Theta, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_285_pair : verseCount .Greek v0_285 = 73 ∧ verseTotal .Greek v0_285 = 8759 := ⟨rfl, rfl⟩

/-- Romans 11:8 (Pym 105, 13331). -/
def v0_286 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha, .Nu, .Upsilon, .Xi, .Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal]
  ]
theorem v0_286_pair : verseCount .Greek v0_286 = 105 ∧ verseTotal .Greek v0_286 = 13331 := ⟨rfl, rfl⟩

/-- Romans 11:9 (Pym 91, 6983). -/
def v0_287 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta, .Tau, .Omega],
    [.Eta],
    [.Tau, .Rho, .Alpha, .Pi, .Epsilon, .Zeta, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Gamma, .Iota, .Delta, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Eta, .Rho, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Alpha, .Pi, .Omicron, .Delta, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_287_pair : verseCount .Greek v0_287 = 91 ∧ verseTotal .Greek v0_287 = 6983 := ⟨rfl, rfl⟩

/-- Romans 11:10 (Pym 74, 11001). -/
def v0_288 : VerseOf .Greek := [
    [.Sigma, .Kappa, .Omicron, .Tau, .Iota, .Sigma, .Theta, .Eta, .Tau, .Omega, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omega, .Tau, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Alpha, .Mu, .Psi, .Omicron, .Nu]
  ]
theorem v0_288_pair : verseCount .Greek v0_288 = 74 ∧ verseTotal .Greek v0_288 = 11001 := ⟨rfl, rfl⟩

/-- Romans 11:11 (Pym 99, 13971). -/
def v0_289 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Omicron, .Upsilon, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Pi, .Tau, .Alpha, .Iota, .Sigma, .Alpha, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Epsilon, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Mu, .Eta],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Iota, .Tau, .Omicron],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Pi, .Tau, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Eta],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Rho, .Alpha, .Zeta, .Eta, .Lambda, .Omega, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_289_pair : verseCount .Greek v0_289 = 99 ∧ verseTotal .Greek v0_289 = 13971 := ⟨rfl, rfl⟩

/-- Romans 11:12 (Pym 85, 14322). -/
def v0_290 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Rho, .Alpha, .Pi, .Tau, .Omega, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Eta, .Tau, .Tau, .Eta, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Pi, .Omicron, .Sigma, .Omega],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_290_pair : verseCount .Greek v0_290 = 85 ∧ verseTotal .Greek v0_290 = 14322 := ⟨rfl, rfl⟩

/-- Romans 11:13 (Pym 75, 8600). -/
def v0_291 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Phi],
    [.Omicron, .Sigma, .Omicron, .Nu],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Delta, .Omicron, .Xi, .Alpha, .Zeta, .Omega]
  ]
theorem v0_291_pair : verseCount .Greek v0_291 = 75 ∧ verseTotal .Greek v0_291 = 8600 := ⟨rfl, rfl⟩

/-- Romans 11:14 (Pym 45, 8520). -/
def v0_292 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Pi, .Omega, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Zeta, .Eta, .Lambda, .Omega, .Sigma, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omega, .Sigma, .Omega],
    [.Tau, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_292_pair : verseCount .Greek v0_292 = 45 ∧ verseTotal .Greek v0_292 = 8520 := ⟨rfl, rfl⟩

/-- Romans 11:15 (Pym 62, 7017). -/
def v0_293 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Eta],
    [.Alpha, .Pi, .Omicron, .Beta, .Omicron, .Lambda, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Lambda, .Alpha, .Gamma, .Eta],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Lambda, .Eta, .Mu, .Psi, .Iota, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Zeta, .Omega, .Eta],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu]
  ]
theorem v0_293_pair : verseCount .Greek v0_293 = 62 ∧ verseTotal .Greek v0_293 = 7017 := ⟨rfl, rfl⟩

/-- Romans 11:16 (Pym 51, 2713). -/
def v0_294 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Eta],
    [.Alpha, .Pi, .Alpha, .Rho, .Chi, .Eta],
    [.Alpha, .Gamma, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Phi, .Upsilon, .Rho, .Alpha, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Eta],
    [.Rho, .Iota, .Zeta, .Alpha],
    [.Alpha, .Gamma, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Kappa, .Lambda, .Alpha, .Delta, .Omicron, .Iota]
  ]
theorem v0_294_pair : verseCount .Greek v0_294 = 51 ∧ verseTotal .Greek v0_294 = 2713 := ⟨rfl, rfl⟩

/-- Romans 11:17 (Pym 115, 12691). -/
def v0_295 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Lambda, .Alpha, .Delta, .Omega, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Kappa, .Lambda, .Alpha, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Sigma, .Upsilon],
    [.Delta, .Epsilon],
    [.Alpha, .Gamma, .Rho, .Iota, .Epsilon, .Lambda, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Omega, .Nu],
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Epsilon, .Nu, .Tau, .Rho, .Iota, .Sigma, .Theta, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Rho, .Iota, .Zeta, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Omicron, .Tau, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Upsilon]
  ]
theorem v0_295_pair : verseCount .Greek v0_295 = 115 ∧ verseTotal .Greek v0_295 = 12691 := ⟨rfl, rfl⟩

/-- Romans 11:18 (Pym 68, 8540). -/
def v0_296 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Alpha, .Upsilon, .Chi, .Omega],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Lambda, .Alpha, .Delta, .Omega, .Nu],
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Alpha, .Upsilon, .Chi, .Alpha, .Sigma, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Sigma, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Rho, .Iota, .Zeta, .Alpha, .Nu],
    [.Beta, .Alpha, .Sigma, .Tau, .Alpha, .Zeta, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Eta],
    [.Rho, .Iota, .Zeta, .Alpha],
    [.Sigma, .Epsilon]
  ]
theorem v0_296_pair : verseCount .Greek v0_296 = 68 ∧ verseTotal .Greek v0_296 = 8540 := ⟨rfl, rfl⟩

/-- Romans 11:19 (Pym 43, 3935). -/
def v0_297 : VerseOf .Greek := [
    [.Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Kappa, .Lambda, .Alpha, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Lambda, .Alpha, .Delta, .Omicron, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Gamma, .Kappa, .Epsilon, .Nu, .Tau, .Rho, .Iota, .Sigma, .Theta, .Omega]
  ]
theorem v0_297_pair : verseCount .Greek v0_297 = 43 ∧ verseTotal .Greek v0_297 = 3935 := ⟨rfl, rfl⟩

/-- Romans 11:20 (Pym 67, 7832). -/
def v0_298 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Tau, .Eta],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Iota, .Alpha],
    [.Epsilon, .Xi, .Epsilon, .Kappa, .Lambda, .Alpha, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Sigma, .Upsilon],
    [.Delta, .Epsilon],
    [.Tau, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Alpha, .SigmaFinal],
    [.Mu, .Eta],
    [.Upsilon, .Psi, .Eta, .Lambda, .Alpha],
    [.Phi, .Rho, .Omicron, .Nu, .Epsilon, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon]
  ]
theorem v0_298_pair : verseCount .Greek v0_298 = 67 ∧ verseTotal .Greek v0_298 = 7832 := ⟨rfl, rfl⟩

/-- Romans 11:21 (Pym 54, 7771). -/
def v0_299 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Phi, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Lambda, .Alpha, .Delta, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Phi, .Epsilon, .Iota, .Sigma, .Alpha, .Tau, .Omicron],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Sigma, .Omicron, .Upsilon],
    [.Phi, .Epsilon, .Iota, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_299_pair : verseCount .Greek v0_299 = 54 ∧ verseTotal .Greek v0_299 = 7771 := ⟨rfl, rfl⟩

/-- Romans 11:22 (Pym 118, 12580). -/
def v0_300 : VerseOf .Greek := [
    [.Iota, .Delta, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Chi, .Rho, .Eta, .Sigma, .Tau, .Omicron, .Tau, .Eta, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Tau, .Omicron, .Mu, .Iota, .Alpha, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Tau, .Omicron, .Mu, .Iota, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Delta, .Epsilon],
    [.Sigma, .Epsilon],
    [.Chi, .Rho, .Eta, .Sigma, .Tau, .Omicron, .Tau, .Eta, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Tau, .Eta],
    [.Chi, .Rho, .Eta, .Sigma, .Tau, .Omicron, .Tau, .Eta, .Tau, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Epsilon, .Kappa, .Kappa, .Omicron, .Pi, .Eta, .Sigma, .Eta]
  ]
theorem v0_300_pair : verseCount .Greek v0_300 = 118 ∧ verseTotal .Greek v0_300 = 12580 := ⟨rfl, rfl⟩

/-- Romans 11:23 (Pym 92, 8044). -/
def v0_301 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Pi, .Iota, .Mu, .Epsilon, .Nu, .Omega, .Sigma, .Iota],
    [.Tau, .Eta],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Iota, .Alpha],
    [.Epsilon, .Gamma, .Kappa, .Epsilon, .Nu, .Tau, .Rho, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Gamma, .Kappa, .Epsilon, .Nu, .Tau, .Rho, .Iota, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_301_pair : verseCount .Greek v0_301 = 92 ∧ verseTotal .Greek v0_301 = 8044 := ⟨rfl, rfl⟩

/-- Romans 11:24 (Pym 132, 12123). -/
def v0_302 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Sigma, .Upsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Phi, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Kappa, .Omicron, .Pi, .Eta, .SigmaFinal],
    [.Alpha, .Gamma, .Rho, .Iota, .Epsilon, .Lambda, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Phi, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Epsilon, .Nu, .Tau, .Rho, .Iota, .Sigma, .Theta, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Lambda, .Iota, .Epsilon, .Lambda, .Alpha, .Iota, .Omicron, .Nu],
    [.Pi, .Omicron, .Sigma, .Omega],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Phi, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Gamma, .Kappa, .Epsilon, .Nu, .Tau, .Rho, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Iota, .Delta, .Iota, .Alpha],
    [.Epsilon, .Lambda, .Alpha, .Iota, .Alpha]
  ]
theorem v0_302_pair : verseCount .Greek v0_302 = 132 ∧ verseTotal .Greek v0_302 = 12123 := ⟨rfl, rfl⟩

/-- Romans 11:25 (Pym 130, 17926). -/
def v0_303 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Gamma, .Nu, .Omicron, .Epsilon, .Iota, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Tau, .Omicron],
    [.Mu, .Upsilon, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Eta, .Tau, .Epsilon],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Phi, .Rho, .Omicron, .Nu, .Iota, .Mu, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Omega, .Rho, .Omega, .Sigma, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Mu, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Mu, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Eta]
  ]
theorem v0_303_pair : verseCount .Greek v0_303 = 130 ∧ verseTotal .Greek v0_303 = 17926 := ⟨rfl, rfl⟩

/-- Romans 11:26 (Pym 85, 10549). -/
def v0_304 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Pi, .Alpha, .SigmaFinal],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Sigma, .Omega, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Eta, .Xi, .Epsilon, .Iota],
    [.Epsilon, .Kappa],
    [.Sigma, .Iota, .Omega, .Nu],
    [.Omicron],
    [.Rho, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Epsilon, .Iota],
    [.Alpha, .Sigma, .Epsilon, .Beta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta]
  ]
theorem v0_304_pair : verseCount .Greek v0_304 = 85 ∧ verseTotal .Greek v0_304 = 10549 := ⟨rfl, rfl⟩

/-- Romans 11:27 (Pym 56, 6998). -/
def v0_305 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Eta],
    [.Pi, .Alpha, .Rho],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Eta],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Alpha, .Phi, .Epsilon, .Lambda, .Omega, .Mu, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_305_pair : verseCount .Greek v0_305 = 56 ∧ verseTotal .Greek v0_305 = 6998 := ⟨rfl, rfl⟩

/-- Romans 11:28 (Pym 69, 5833). -/
def v0_306 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Mu, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Epsilon, .Chi, .Theta, .Rho, .Omicron, .Iota],
    [.Delta, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Kappa, .Lambda, .Omicron, .Gamma, .Eta, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal]
  ]
theorem v0_306_pair : verseCount .Greek v0_306 = 69 ∧ verseTotal .Greek v0_306 = 5833 := ⟨rfl, rfl⟩

/-- Romans 11:29 (Pym 42, 4150). -/
def v0_307 : VerseOf .Greek := [
    [.Alpha, .Mu, .Epsilon, .Tau, .Alpha, .Mu, .Epsilon, .Lambda, .Eta, .Tau, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Alpha],
    [.Chi, .Alpha, .Rho, .Iota, .Sigma, .Mu, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Kappa, .Lambda, .Eta, .Sigma, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_307_pair : verseCount .Greek v0_307 = 42 ∧ verseTotal .Greek v0_307 = 4150 := ⟨rfl, rfl⟩

/-- Romans 11:30 (Pym 61, 8170). -/
def v0_308 : VerseOf .Greek := [
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Eta, .Pi, .Epsilon, .Iota, .Theta, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Nu, .Upsilon, .Nu],
    [.Delta, .Epsilon],
    [.Eta, .Lambda, .Epsilon, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Tau, .Eta],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Epsilon, .Iota, .Theta, .Epsilon, .Iota, .Alpha]
  ]
theorem v0_308_pair : verseCount .Greek v0_308 = 61 ∧ verseTotal .Greek v0_308 = 8170 := ⟨rfl, rfl⟩

/-- Romans 11:31 (Pym 62, 8817). -/
def v0_309 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Eta, .Pi, .Epsilon, .Iota, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Omega],
    [.Upsilon, .Mu, .Epsilon, .Tau, .Epsilon, .Rho, .Omega],
    [.Epsilon, .Lambda, .Epsilon, .Epsilon, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Theta, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_309_pair : verseCount .Greek v0_309 = 62 ∧ verseTotal .Greek v0_309 = 8817 := ⟨rfl, rfl⟩

/-- Romans 11:32 (Pym 60, 5340). -/
def v0_310 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Kappa, .Lambda, .Epsilon, .Iota, .Sigma, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Iota, .Theta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Sigma, .Eta]
  ]
theorem v0_310_pair : verseCount .Greek v0_310 = 60 ∧ verseTotal .Greek v0_310 = 5340 := ⟨rfl, rfl⟩

/-- Romans 11:33 (Pym 91, 12676). -/
def v0_311 : VerseOf .Greek := [
    [.Omega],
    [.Beta, .Alpha, .Theta, .Omicron, .SigmaFinal],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Xi, .Epsilon, .Rho, .Alpha, .Upsilon, .Nu, .Eta, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Kappa, .Rho, .Iota, .Mu, .Alpha, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Xi, .Iota, .Chi, .Nu, .Iota, .Alpha, .Sigma, .Tau, .Omicron, .Iota],
    [.Alpha, .Iota],
    [.Omicron, .Delta, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_311_pair : verseCount .Greek v0_311 = 91 ∧ verseTotal .Greek v0_311 = 12676 := ⟨rfl, rfl⟩

/-- Romans 11:34 (Pym 45, 6581). -/
def v0_312 : VerseOf .Greek := [
    [.Tau, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Gamma, .Nu, .Omega],
    [.Nu, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Mu, .Beta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron]
  ]
theorem v0_312_pair : verseCount .Greek v0_312 = 45 ∧ verseTotal .Greek v0_312 = 6581 := ⟨rfl, rfl⟩

/-- Romans 11:35 (Pym 39, 5794). -/
def v0_313 : VerseOf .Greek := [
    [.Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Tau, .Alpha, .Pi, .Omicron, .Delta, .Omicron, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_313_pair : verseCount .Greek v0_313 = 39 ∧ verseTotal .Greek v0_313 = 5794 := ⟨rfl, rfl⟩

/-- Romans 11:36 (Pym 64, 8622). -/
def v0_314 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Eta],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Alpha, .Mu, .Eta, .Nu]
  ]
theorem v0_314_pair : verseCount .Greek v0_314 = 64 ∧ verseTotal .Greek v0_314 = 8622 := ⟨rfl, rfl⟩

/-- Romans 12:1 (Pym 118, 17641). -/
def v0_315 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omega],
    [.Omicron, .Upsilon, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Iota, .Kappa, .Tau, .Iota, .Rho, .Mu, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Zeta, .Omega, .Sigma, .Alpha, .Nu],
    [.Alpha, .Gamma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Upsilon, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Tau, .Eta, .Nu],
    [.Lambda, .Omicron, .Gamma, .Iota, .Kappa, .Eta, .Nu],
    [.Lambda, .Alpha, .Tau, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_315_pair : verseCount .Greek v0_315 = 118 ∧ verseTotal .Greek v0_315 = 17641 := ⟨rfl, rfl⟩

/-- Romans 12:2 (Pym 134, 15960). -/
def v0_316 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Sigma, .Upsilon, .Sigma, .Chi, .Eta, .Mu, .Alpha, .Tau, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omega],
    [.Alpha, .Iota, .Omega, .Nu, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha, .Mu, .Omicron, .Rho, .Phi, .Omicron, .Upsilon, .Sigma, .Theta, .Epsilon],
    [.Tau, .Eta],
    [.Alpha, .Nu, .Alpha, .Kappa, .Alpha, .Iota, .Nu, .Omega, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Alpha, .Zeta, .Epsilon, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Iota],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omicron, .Nu]
  ]
theorem v0_316_pair : verseCount .Greek v0_316 = 134 ∧ verseTotal .Greek v0_316 = 15960 := ⟨rfl, rfl⟩

/-- Romans 12:3 (Pym 137, 17351). -/
def v0_317 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Theta, .Epsilon, .Iota, .Sigma, .Eta, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Mu, .Eta],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Phi, .Rho, .Omicron, .Nu, .Epsilon, .Iota, .Nu],
    [.Pi, .Alpha, .Rho],
    [.Omicron],
    [.Delta, .Epsilon, .Iota],
    [.Phi, .Rho, .Omicron, .Nu, .Epsilon, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Phi, .Rho, .Omicron, .Nu, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Phi, .Rho, .Omicron, .Nu, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omega],
    [.Omega, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon, .Rho, .Iota, .Sigma, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_317_pair : verseCount .Greek v0_317 = 137 ∧ verseTotal .Greek v0_317 = 17351 := ⟨rfl, rfl⟩

/-- Romans 12:4 (Pym 69, 6188). -/
def v0_318 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Alpha, .Pi, .Epsilon, .Rho],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Nu],
    [.Epsilon, .Nu, .Iota],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Mu, .Epsilon, .Lambda, .Eta],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Mu, .Epsilon, .Lambda, .Eta],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Pi, .Rho, .Alpha, .Xi, .Iota, .Nu]
  ]
theorem v0_318_pair : verseCount .Greek v0_318 = 69 ∧ verseTotal .Greek v0_318 = 6188 := ⟨rfl, rfl⟩

/-- Romans 12:5 (Pym 53, 7257). -/
def v0_319 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Omicron, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Theta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omega, .Nu],
    [.Mu, .Epsilon, .Lambda, .Eta]
  ]
theorem v0_319_pair : verseCount .Greek v0_319 = 53 ∧ verseTotal .Greek v0_319 = 7257 := ⟨rfl, rfl⟩

/-- Romans 12:6 (Pym 92, 9877). -/
def v0_320 : VerseOf .Greek := [
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Chi, .Alpha, .Rho, .Iota, .Sigma, .Mu, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Theta, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Delta, .Iota, .Alpha, .Phi, .Omicron, .Rho, .Alpha],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Nu, .Alpha, .Lambda, .Omicron, .Gamma, .Iota, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_320_pair : verseCount .Greek v0_320 = 92 ∧ verseTotal .Greek v0_320 = 9877 := ⟨rfl, rfl⟩

/-- Romans 12:7 (Pym 52, 3188). -/
def v0_321 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Iota, .Alpha]
  ]
theorem v0_321_pair : verseCount .Greek v0_321 = 52 ∧ verseTotal .Greek v0_321 = 3188 := ⟨rfl, rfl⟩

/-- Romans 12:8 (Pym 87, 8106). -/
def v0_322 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Sigma, .Epsilon, .Iota],
    [.Omicron],
    [.Mu, .Epsilon, .Tau, .Alpha, .Delta, .Iota, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Pi, .Lambda, .Omicron, .Tau, .Eta, .Tau, .Iota],
    [.Omicron],
    [.Pi, .Rho, .Omicron, .Iota, .Sigma, .Tau, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Sigma, .Pi, .Omicron, .Upsilon, .Delta, .Eta],
    [.Omicron],
    [.Epsilon, .Lambda, .Epsilon, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Iota, .Lambda, .Alpha, .Rho, .Omicron, .Tau, .Eta, .Tau, .Iota]
  ]
theorem v0_322_pair : verseCount .Greek v0_322 = 87 ∧ verseTotal .Greek v0_322 = 8106 := ⟨rfl, rfl⟩

/-- Romans 12:9 (Pym 56, 7318). -/
def v0_323 : VerseOf .Greek := [
    [.Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Alpha, .Nu, .Upsilon, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Upsilon, .Gamma, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Nu],
    [.Kappa, .Omicron, .Lambda, .Lambda, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omega],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omega]
  ]
theorem v0_323_pair : verseCount .Greek v0_323 = 56 ∧ verseTotal .Greek v0_323 = 7318 := ⟨rfl, rfl⟩

/-- Romans 12:10 (Pym 60, 6087). -/
def v0_324 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Phi, .Iota, .Lambda, .Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Iota, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Phi, .Iota, .Lambda, .Omicron, .Sigma, .Tau, .Omicron, .Rho, .Gamma, .Omicron, .Iota],
    [.Tau, .Eta],
    [.Tau, .Iota, .Mu, .Eta],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Eta, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v0_324_pair : verseCount .Greek v0_324 = 60 ∧ verseTotal .Greek v0_324 = 6087 := ⟨rfl, rfl⟩

/-- Romans 12:11 (Pym 52, 8033). -/
def v0_325 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Sigma, .Pi, .Omicron, .Upsilon, .Delta, .Eta],
    [.Mu, .Eta],
    [.Omicron, .Kappa, .Nu, .Eta, .Rho, .Omicron, .Iota],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Zeta, .Epsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_325_pair : verseCount .Greek v0_325 = 52 ∧ verseTotal .Greek v0_325 = 8033 := ⟨rfl, rfl⟩

/-- Romans 12:12 (Pym 62, 7897). -/
def v0_326 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Iota],
    [.Chi, .Alpha, .Iota, .Rho, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta],
    [.Theta, .Lambda, .Iota, .Psi, .Epsilon, .Iota],
    [.Upsilon, .Pi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Rho, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_326_pair : verseCount .Greek v0_326 = 62 ∧ verseTotal .Greek v0_326 = 7897 := ⟨rfl, rfl⟩

/-- Romans 12:13 (Pym 53, 8079). -/
def v0_327 : VerseOf .Greek := [
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Phi, .Iota, .Lambda, .Omicron, .Xi, .Epsilon, .Nu, .Iota, .Alpha, .Nu],
    [.Delta, .Iota, .Omega, .Kappa, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_327_pair : verseCount .Greek v0_327 = 53 ∧ verseTotal .Greek v0_327 = 8079 := ⟨rfl, rfl⟩

/-- Romans 12:14 (Pym 45, 4797). -/
def v0_328 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Iota, .Omega, .Kappa, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Alpha, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_328_pair : verseCount .Greek v0_328 = 45 ∧ verseTotal .Greek v0_328 = 4797 := ⟨rfl, rfl⟩

/-- Romans 12:15 (Pym 40, 4906). -/
def v0_329 : VerseOf .Greek := [
    [.Chi, .Alpha, .Iota, .Rho, .Epsilon, .Iota, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Chi, .Alpha, .Iota, .Rho, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Kappa, .Lambda, .Alpha, .Iota, .Epsilon, .Iota, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Kappa, .Lambda, .Alpha, .Iota, .Omicron, .Nu, .Tau, .Omega, .Nu]
  ]
theorem v0_329_pair : verseCount .Greek v0_329 = 40 ∧ verseTotal .Greek v0_329 = 4906 := ⟨rfl, rfl⟩

/-- Romans 12:16 (Pym 103, 11798). -/
def v0_330 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Phi, .Rho, .Omicron, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Tau, .Alpha],
    [.Upsilon, .Psi, .Eta, .Lambda, .Alpha],
    [.Phi, .Rho, .Omicron, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Pi, .Alpha, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Mu, .Eta],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Phi, .Rho, .Omicron, .Nu, .Iota, .Mu, .Omicron, .Iota],
    [.Pi, .Alpha, .Rho],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_330_pair : verseCount .Greek v0_330 = 103 ∧ verseTotal .Greek v0_330 = 11798 := ⟨rfl, rfl⟩

/-- Romans 12:17 (Pym 68, 7247). -/
def v0_331 : VerseOf .Greek := [
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Iota],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Nu],
    [.Alpha, .Nu, .Tau, .Iota],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Delta, .Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Nu, .Omicron, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Lambda, .Alpha],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu]
  ]
theorem v0_331_pair : verseCount .Greek v0_331 = 68 ∧ verseTotal .Greek v0_331 = 7247 := ⟨rfl, rfl⟩

/-- Romans 12:18 (Pym 47, 7335). -/
def v0_332 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_332_pair : verseCount .Greek v0_332 = 47 ∧ verseTotal .Greek v0_332 = 7335 := ⟨rfl, rfl⟩

/-- Romans 12:19 (Pym 96, 9657). -/
def v0_333 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Delta, .Iota, .Kappa, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Delta, .Omicron, .Tau, .Epsilon],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Rho, .Gamma, .Eta],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Epsilon, .Kappa, .Delta, .Iota, .Kappa, .Eta, .Sigma, .Iota, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Alpha, .Nu, .Tau, .Alpha, .Pi, .Omicron, .Delta, .Omega, .Sigma, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal]
  ]
theorem v0_333_pair : verseCount .Greek v0_333 = 96 ∧ verseTotal .Greek v0_333 = 9657 := ⟨rfl, rfl⟩

/-- Romans 12:20 (Pym 104, 14079). -/
def v0_334 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Alpha, .Nu],
    [.Pi, .Epsilon, .Iota, .Nu, .Alpha],
    [.Omicron],
    [.Epsilon, .Chi, .Theta, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Psi, .Omega, .Mu, .Iota, .Zeta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Iota, .Psi, .Alpha],
    [.Pi, .Omicron, .Tau, .Iota, .Zeta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Omicron, .Iota, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Alpha, .Kappa, .Alpha, .SigmaFinal],
    [.Pi, .Upsilon, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Omega, .Rho, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_334_pair : verseCount .Greek v0_334 = 104 ∧ verseTotal .Greek v0_334 = 14079 := ⟨rfl, rfl⟩

/-- Romans 12:21 (Pym 41, 5402). -/
def v0_335 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Nu, .Iota, .Kappa, .Omega],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Nu, .Iota, .Kappa, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omega],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Nu]
  ]
theorem v0_335_pair : verseCount .Greek v0_335 = 41 ∧ verseTotal .Greek v0_335 = 5402 := ⟨rfl, rfl⟩

/-- Romans 13:1 (Pym 99, 12989). -/
def v0_336 : VerseOf .Greek := [
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Psi, .Upsilon, .Chi, .Eta],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Sigma, .Sigma, .Epsilon, .Sigma, .Theta, .Omega],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Upsilon, .Pi, .Omicron],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Epsilon, .Tau, .Alpha, .Gamma, .Mu, .Epsilon, .Nu, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v0_336_pair : verseCount .Greek v0_336 = 99 ∧ verseTotal .Greek v0_336 = 12989 := ⟨rfl, rfl⟩

/-- Romans 13:2 (Pym 91, 10086). -/
def v0_337 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Omicron],
    [.Alpha, .Nu, .Tau, .Iota, .Tau, .Alpha, .Sigma, .Sigma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Eta],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Tau, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha, .Tau, .Alpha, .Gamma, .Eta],
    [.Alpha, .Nu, .Theta, .Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Nu, .Theta, .Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Mu, .Alpha],
    [.Lambda, .Eta, .Mu, .Psi, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_337_pair : verseCount .Greek v0_337 = 91 ∧ verseTotal .Greek v0_337 = 10086 := ⟨rfl, rfl⟩

/-- Romans 13:3 (Pym 112, 12449). -/
def v0_338 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Phi, .Omicron, .Beta, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omega],
    [.Epsilon, .Rho, .Gamma, .Omega],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omega],
    [.Kappa, .Alpha, .Kappa, .Omega],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Phi, .Omicron, .Beta, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Iota, .Nu, .Omicron, .Nu],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_338_pair : verseCount .Greek v0_338 = 112 ∧ verseTotal .Greek v0_338 = 12449 := ⟨rfl, rfl⟩

/-- Romans 13:4 (Pym 134, 12041). -/
def v0_339 : VerseOf .Greek := [
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .SigmaFinal],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Iota, .Kappa, .Eta],
    [.Tau, .Eta, .Nu],
    [.Mu, .Alpha, .Chi, .Alpha, .Iota, .Rho, .Alpha, .Nu],
    [.Phi, .Omicron, .Rho, .Epsilon, .Iota],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Kappa, .Delta, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Rho, .Gamma, .Eta, .Nu],
    [.Tau, .Omega],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Nu],
    [.Pi, .Rho, .Alpha, .Sigma, .Sigma, .Omicron, .Nu, .Tau, .Iota]
  ]
theorem v0_339_pair : verseCount .Greek v0_339 = 134 ∧ verseTotal .Greek v0_339 = 12041 := ⟨rfl, rfl⟩

/-- Romans 13:5 (Pym 62, 4400). -/
def v0_340 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Alpha, .Nu, .Alpha, .Gamma, .Kappa, .Eta],
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Sigma, .Sigma, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Rho, .Gamma, .Eta, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Delta, .Eta, .Sigma, .Iota, .Nu]
  ]
theorem v0_340_pair : verseCount .Greek v0_340 = 62 ∧ verseTotal .Greek v0_340 = 4400 := ⟨rfl, rfl⟩

/-- Romans 13:6 (Pym 77, 9273). -/
def v0_341 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omicron, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Lambda, .Epsilon, .Iota, .Tau, .Omicron, .Upsilon, .Rho, .Gamma, .Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Rho, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_341_pair : verseCount .Greek v0_341 = 77 ∧ verseTotal .Greek v0_341 = 9273 := ⟨rfl, rfl⟩

/-- Romans 13:7 (Pym 91, 14664). -/
def v0_342 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Delta, .Omicron, .Tau, .Epsilon],
    [.Pi, .Alpha, .Sigma, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Alpha, .SigmaFinal],
    [.Tau, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Phi, .Omicron, .Rho, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Phi, .Omicron, .Rho, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Tau, .Omicron],
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Phi, .Omicron, .Beta, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Phi, .Omicron, .Beta, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Tau, .Eta, .Nu],
    [.Tau, .Iota, .Mu, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Tau, .Iota, .Mu, .Eta, .Nu]
  ]
theorem v0_342_pair : verseCount .Greek v0_342 = 91 ∧ verseTotal .Greek v0_342 = 14664 := ⟨rfl, rfl⟩

/-- Romans 13:8 (Pym 73, 6004). -/
def v0_343 : VerseOf .Greek := [
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Iota],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Tau, .Omicron],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha, .Nu],
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Pi, .Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Kappa, .Epsilon, .Nu]
  ]
theorem v0_343_pair : verseCount .Greek v0_343 = 73 ∧ verseTotal .Greek v0_343 = 6004 := ⟨rfl, rfl⟩

/-- Romans 13:9 (Pym 133, 19276). -/
def v0_344 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Iota, .Chi, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Phi, .Omicron, .Nu, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Kappa, .Lambda, .Epsilon, .Psi, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Alpha, .Nu, .Alpha, .Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Alpha, .Iota, .Omicron, .Upsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Lambda, .Eta, .Sigma, .Iota, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_344_pair : verseCount .Greek v0_344 = 133 ∧ verseTotal .Greek v0_344 = 19276 := ⟨rfl, rfl⟩

/-- Romans 13:10 (Pym 53, 5042). -/
def v0_345 : VerseOf .Greek := [
    [.Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Tau, .Omega],
    [.Pi, .Lambda, .Eta, .Sigma, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Mu, .Alpha],
    [.Omicron, .Upsilon, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta]
  ]
theorem v0_345_pair : verseCount .Greek v0_345 = 53 ∧ verseTotal .Greek v0_345 = 5042 := ⟨rfl, rfl⟩

/-- Romans 13:11 (Pym 96, 11178). -/
def v0_346 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Iota, .Delta, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omega, .Rho, .Alpha],
    [.Eta, .Delta, .Eta],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Upsilon, .Pi, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Eta],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha],
    [.Eta],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu]
  ]
theorem v0_346_pair : verseCount .Greek v0_346 = 96 ∧ verseTotal .Greek v0_346 = 11178 := ⟨rfl, rfl⟩

/-- Romans 13:12 (Pym 84, 10532). -/
def v0_347 : VerseOf .Greek := [
    [.Eta],
    [.Nu, .Upsilon, .Xi],
    [.Pi, .Rho, .Omicron, .Epsilon, .Kappa, .Omicron, .Psi, .Epsilon, .Nu],
    [.Eta],
    [.Delta, .Epsilon],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Eta, .Gamma, .Gamma, .Iota, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron, .Beta, .Alpha, .Lambda, .Omega, .Mu, .Epsilon, .Theta, .Alpha],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Kappa, .Omicron, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu, .Delta, .Upsilon, .Sigma, .Omega, .Mu, .Epsilon, .Theta, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Alpha],
    [.Omicron, .Pi, .Lambda, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Phi, .Omega, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_347_pair : verseCount .Greek v0_347 = 84 ∧ verseTotal .Greek v0_347 = 10532 := ⟨rfl, rfl⟩

/-- Romans 13:13 (Pym 85, 8953). -/
def v0_348 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Upsilon, .Sigma, .Chi, .Eta, .Mu, .Omicron, .Nu, .Omega, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Eta, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Mu, .Eta],
    [.Kappa, .Omega, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Theta, .Alpha, .Iota, .SigmaFinal],
    [.Mu, .Eta],
    [.Kappa, .Omicron, .Iota, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Sigma, .Epsilon, .Lambda, .Gamma, .Epsilon, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Mu, .Eta],
    [.Epsilon, .Rho, .Iota, .Delta, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Zeta, .Eta, .Lambda, .Omega]
  ]
theorem v0_348_pair : verseCount .Greek v0_348 = 85 ∧ verseTotal .Greek v0_348 = 8953 := ⟨rfl, rfl⟩

/-- Romans 13:14 (Pym 77, 7042). -/
def v0_349 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Nu, .Delta, .Upsilon, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Nu, .Omicron, .Iota, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_349_pair : verseCount .Greek v0_349 = 77 ∧ verseTotal .Greek v0_349 = 7042 := ⟨rfl, rfl⟩

/-- Romans 14:1 (Pym 63, 5262). -/
def v0_350 : VerseOf .Greek := [
    [.Tau, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Alpha],
    [.Tau, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Mu, .Omega, .Nu]
  ]
theorem v0_350_pair : verseCount .Greek v0_350 = 63 ∧ verseTotal .Greek v0_350 = 5262 := ⟨rfl, rfl⟩

/-- Romans 14:2 (Pym 46, 4492). -/
def v0_351 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Iota],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Omega, .Nu],
    [.Lambda, .Alpha, .Chi, .Alpha, .Nu, .Alpha],
    [.Epsilon, .Sigma, .Theta, .Iota, .Epsilon, .Iota]
  ]
theorem v0_351_pair : verseCount .Greek v0_351 = 46 ∧ verseTotal .Greek v0_351 = 4492 := ⟨rfl, rfl⟩

/-- Romans 14:3 (Pym 88, 9760). -/
def v0_352 : VerseOf .Greek := [
    [.Omicron],
    [.Epsilon, .Sigma, .Theta, .Iota, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Sigma, .Theta, .Iota, .Omicron, .Nu, .Tau, .Alpha],
    [.Mu, .Eta],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .Tau, .Omega],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Epsilon, .Sigma, .Theta, .Iota, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Theta, .Iota, .Omicron, .Nu, .Tau, .Alpha],
    [.Mu, .Eta],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Tau, .Omega],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Omicron]
  ]
theorem v0_352_pair : verseCount .Greek v0_352 = 88 ∧ verseTotal .Greek v0_352 = 9760 := ⟨rfl, rfl⟩

/-- Romans 14:4 (Pym 94, 11966). -/
def v0_353 : VerseOf .Greek := [
    [.Sigma, .Upsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Kappa, .Rho, .Iota, .Nu, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Tau, .Rho, .Iota, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Epsilon, .Tau, .Eta, .Nu],
    [.Tau, .Omega],
    [.Iota, .Delta, .Iota, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Iota],
    [.Eta],
    [.Pi, .Iota, .Pi, .Tau, .Epsilon, .Iota],
    [.Sigma, .Tau, .Alpha, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Sigma, .Tau, .Eta, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_353_pair : verseCount .Greek v0_353 = 94 ∧ verseTotal .Greek v0_353 = 11966 := ⟨rfl, rfl⟩

/-- Romans 14:5 (Pym 78, 7046). -/
def v0_354 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Pi, .Alpha, .Rho],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Delta, .Iota, .Omega],
    [.Nu, .Omicron, .Iota],
    [.Pi, .Lambda, .Eta, .Rho, .Omicron, .Phi, .Omicron, .Rho, .Epsilon, .Iota, .Sigma, .Theta, .Omega]
  ]
theorem v0_354_pair : verseCount .Greek v0_354 = 78 ∧ verseTotal .Greek v0_354 = 7046 := ⟨rfl, rfl⟩

/-- Romans 14:6 (Pym 110, 17518). -/
def v0_355 : VerseOf .Greek := [
    [.Omicron],
    [.Phi, .Rho, .Omicron, .Nu, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Phi, .Rho, .Omicron, .Nu, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Sigma, .Theta, .Iota, .Omega, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Epsilon, .Sigma, .Theta, .Iota, .Epsilon, .Iota],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Mu, .Eta],
    [.Epsilon, .Sigma, .Theta, .Iota, .Omega, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Theta, .Iota, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v0_355_pair : verseCount .Greek v0_355 = 110 ∧ verseTotal .Greek v0_355 = 17518 := ⟨rfl, rfl⟩

/-- Romans 14:7 (Pym 44, 5891). -/
def v0_356 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega],
    [.Zeta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Pi, .Omicron, .Theta, .Nu, .Eta, .Sigma, .Kappa, .Epsilon, .Iota]
  ]
theorem v0_356_pair : verseCount .Greek v0_356 = 44 ∧ verseTotal .Greek v0_356 = 5891 := ⟨rfl, rfl⟩

/-- Romans 14:8 (Pym 105, 14973). -/
def v0_357 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Zeta, .Omega, .Mu, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Zeta, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Theta, .Nu, .Eta, .Sigma, .Kappa, .Omega, .Mu, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Alpha, .Pi, .Omicron, .Theta, .Nu, .Eta, .Sigma, .Kappa, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Zeta, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Theta, .Nu, .Eta, .Sigma, .Kappa, .Omega, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu]
  ]
theorem v0_357_pair : verseCount .Greek v0_357 = 105 ∧ verseTotal .Greek v0_357 = 14973 := ⟨rfl, rfl⟩

/-- Romans 14:9 (Pym 64, 7744). -/
def v0_358 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Zeta, .Eta, .Sigma, .Epsilon, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Zeta, .Omega, .Nu, .Tau, .Omega, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon, .Upsilon, .Sigma, .Eta]
  ]
theorem v0_358_pair : verseCount .Greek v0_358 = 64 ∧ verseTotal .Greek v0_358 = 7744 := ⟨rfl, rfl⟩

/-- Romans 14:10 (Pym 94, 11047). -/
def v0_359 : VerseOf .Greek := [
    [.Sigma, .Upsilon],
    [.Delta, .Epsilon],
    [.Tau, .Iota],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Eta],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Tau, .Iota],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Alpha, .Rho, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Tau, .Omega],
    [.Beta, .Eta, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_359_pair : verseCount .Greek v0_359 = 94 ∧ verseTotal .Greek v0_359 = 11047 := ⟨rfl, rfl⟩

/-- Romans 14:11 (Pym 80, 9343). -/
def v0_360 : VerseOf .Greek := [
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Zeta, .Omega],
    [.Epsilon, .Gamma, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Mu, .Psi, .Epsilon, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Gamma, .Omicron, .Nu, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha],
    [.Epsilon, .Xi, .Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v0_360_pair : verseCount .Greek v0_360 = 80 ∧ verseTotal .Greek v0_360 = 9343 := ⟨rfl, rfl⟩

/-- Romans 14:12 (Pym 34, 4409). -/
def v0_361 : VerseOf .Greek := [
    [.Alpha, .Rho, .Alpha],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Delta, .Omega, .Sigma, .Epsilon, .Iota]
  ]
theorem v0_361_pair : verseCount .Greek v0_361 = 34 ∧ verseTotal .Greek v0_361 = 4409 := ⟨rfl, rfl⟩

/-- Romans 14:13 (Pym 85, 8954). -/
def v0_362 : VerseOf .Greek := [
    [.Mu, .Eta, .Kappa, .Epsilon, .Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Nu, .Omega, .Mu, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Rho, .Iota, .Nu, .Alpha, .Tau, .Epsilon],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Mu, .Eta],
    [.Tau, .Iota, .Theta, .Epsilon, .Nu, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Omicron, .Mu, .Mu, .Alpha],
    [.Tau, .Omega],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega],
    [.Eta],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Omicron, .Nu]
  ]
theorem v0_362_pair : verseCount .Greek v0_362 = 85 ∧ verseTotal .Greek v0_362 = 8954 := ⟨rfl, rfl⟩

/-- Romans 14:14 (Pym 91, 9053). -/
def v0_363 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Pi, .Epsilon, .Iota, .Sigma, .Mu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Kappa, .Omicron, .Iota, .Nu, .Omicron, .Nu],
    [.Delta, .Iota],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Tau, .Omega],
    [.Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omega],
    [.Tau, .Iota],
    [.Kappa, .Omicron, .Iota, .Nu, .Omicron, .Nu],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omega],
    [.Kappa, .Omicron, .Iota, .Nu, .Omicron, .Nu]
  ]
theorem v0_363_pair : verseCount .Greek v0_363 = 91 ∧ verseTotal .Greek v0_363 = 9053 := ⟨rfl, rfl⟩

/-- Romans 14:15 (Pym 107, 12157). -/
def v0_364 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Iota, .Alpha],
    [.Beta, .Rho, .Omega, .Mu, .Alpha],
    [.Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Lambda, .Upsilon, .Pi, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Eta],
    [.Tau, .Omega],
    [.Beta, .Rho, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Lambda, .Upsilon, .Epsilon],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Nu]
  ]
theorem v0_364_pair : verseCount .Greek v0_364 = 107 ∧ verseTotal .Greek v0_364 = 12157 := ⟨rfl, rfl⟩

/-- Romans 14:16 (Pym 29, 4167). -/
def v0_365 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Epsilon, .Iota, .Sigma, .Theta, .Omega],
    [.Omicron, .Upsilon, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu]
  ]
theorem v0_365_pair : verseCount .Greek v0_365 = 29 ∧ verseTotal .Greek v0_365 = 4167 := ⟨rfl, rfl⟩

/-- Romans 14:17 (Pym 84, 8098). -/
def v0_366 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Beta, .Rho, .Omega, .Sigma, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Sigma, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Alpha, .Rho, .Alpha],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Gamma, .Iota, .Omega]
  ]
theorem v0_366_pair : verseCount .Greek v0_366 = 84 ∧ verseTotal .Greek v0_366 = 8098 := ⟨rfl, rfl⟩

/-- Romans 14:18 (Pym 64, 12508). -/
def v0_367 : VerseOf .Greek := [
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Tau, .Omega],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Epsilon, .Upsilon, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_367_pair : verseCount .Greek v0_367 = 64 ∧ verseTotal .Greek v0_367 = 12508 := ⟨rfl, rfl⟩

/-- Romans 14:19 (Pym 57, 6365). -/
def v0_368 : VerseOf .Greek := [
    [.Alpha, .Rho, .Alpha],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Omega, .Kappa, .Omega, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_368_pair : verseCount .Greek v0_368 = 57 ∧ verseTotal .Greek v0_368 = 6365 := ⟨rfl, rfl⟩

/-- Romans 14:20 (Pym 94, 11087). -/
def v0_369 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Epsilon, .Nu],
    [.Beta, .Rho, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Upsilon, .Epsilon],
    [.Tau, .Omicron],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega],
    [.Tau, .Omega],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Omicron, .Mu, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Theta, .Iota, .Omicron, .Nu, .Tau, .Iota]
  ]
theorem v0_369_pair : verseCount .Greek v0_369 = 94 ∧ verseTotal .Greek v0_369 = 11087 := ⟨rfl, rfl⟩

/-- Romans 14:21 (Pym 83, 6078). -/
def v0_370 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Mu, .Eta],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Kappa, .Rho, .Epsilon, .Alpha],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Pi, .Iota, .Epsilon, .Iota, .Nu],
    [.Omicron, .Iota, .Nu, .Omicron, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Omega],
    [.Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Omicron, .Pi, .Tau, .Epsilon, .Iota],
    [.Eta],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota]
  ]
theorem v0_370_pair : verseCount .Greek v0_370 = 83 ∧ verseTotal .Greek v0_370 = 6078 := ⟨rfl, rfl⟩

/-- Romans 14:22 (Pym 78, 9843). -/
def v0_371 : VerseOf .Greek := [
    [.Sigma, .Upsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Eta, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Chi, .Epsilon],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Mu, .Eta],
    [.Kappa, .Rho, .Iota, .Nu, .Omega, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Omega],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Alpha, .Zeta, .Epsilon, .Iota]
  ]
theorem v0_371_pair : verseCount .Greek v0_371 = 78 ∧ verseTotal .Greek v0_371 = 9843 := ⟨rfl, rfl⟩

/-- Romans 14:23 (Pym 80, 7893). -/
def v0_372 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Phi, .Alpha, .Gamma, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Epsilon, .Kappa, .Rho, .Iota, .Tau, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Kappa],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Pi, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Kappa],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_372_pair : verseCount .Greek v0_372 = 80 ∧ verseTotal .Greek v0_372 = 7893 := ⟨rfl, rfl⟩

/-- Romans 15:1 (Pym 77, 7671). -/
def v0_373 : VerseOf .Greek := [
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Omicron, .Mu, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .Iota],
    [.Tau, .Alpha],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omega, .Nu],
    [.Beta, .Alpha, .Sigma, .Tau, .Alpha, .Zeta, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Epsilon, .Sigma, .Kappa, .Epsilon, .Iota, .Nu]
  ]
theorem v0_373_pair : verseCount .Greek v0_373 = 77 ∧ verseTotal .Greek v0_373 = 7671 := ⟨rfl, rfl⟩

/-- Romans 15:2 (Pym 52, 6184). -/
def v0_374 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Tau, .Omega],
    [.Pi, .Lambda, .Eta, .Sigma, .Iota, .Omicron, .Nu],
    [.Alpha, .Rho, .Epsilon, .Sigma, .Kappa, .Epsilon, .Tau, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Nu]
  ]
theorem v0_374_pair : verseCount .Greek v0_374 = 52 ∧ verseTotal .Greek v0_374 = 6184 := ⟨rfl, rfl⟩

/-- Romans 15:3 (Pym 88, 10115). -/
def v0_375 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Chi],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega],
    [.Eta, .Rho, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Omicron, .Nu, .Epsilon, .Iota, .Delta, .Iota, .Sigma, .Mu, .Omicron, .Iota],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Nu, .Epsilon, .Iota, .Delta, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Sigma, .Epsilon],
    [.Epsilon, .Pi, .Epsilon, .Pi, .Epsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Pi],
    [.Epsilon, .Mu, .Epsilon]
  ]
theorem v0_375_pair : verseCount .Greek v0_375 = 88 ∧ verseTotal .Greek v0_375 = 10115 := ⟨rfl, rfl⟩

/-- Romans 15:4 (Pym 107, 11365). -/
def v0_376 : VerseOf .Greek := [
    [.Omicron, .Sigma, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Rho, .Omicron, .Epsilon, .Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Eta, .Mu, .Epsilon, .Tau, .Epsilon, .Rho, .Alpha, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Iota, .Alpha, .Nu],
    [.Epsilon, .Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Iota, .Nu, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Rho, .Alpha, .Phi, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Alpha],
    [.Epsilon, .Chi, .Omega, .Mu, .Epsilon, .Nu]
  ]
theorem v0_376_pair : verseCount .Greek v0_376 = 107 ∧ verseTotal .Greek v0_376 = 11365 := ⟨rfl, rfl⟩

/-- Romans 15:5 (Pym 82, 9835). -/
def v0_377 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Delta, .Omega, .Eta],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Phi, .Rho, .Omicron, .Nu, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu]
  ]
theorem v0_377_pair : verseCount .Greek v0_377 = 82 ∧ verseTotal .Greek v0_377 = 9835 := ⟨rfl, rfl⟩

/-- Romans 15:6 (Pym 74, 8419). -/
def v0_378 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Omicron, .Mu, .Omicron, .Theta, .Upsilon, .Mu, .Alpha, .Delta, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Nu, .Iota],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Delta, .Omicron, .Xi, .Alpha, .Zeta, .Eta, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_378_pair : verseCount .Greek v0_378 = 74 ∧ verseTotal .Greek v0_378 = 8419 := ⟨rfl, rfl⟩

/-- Romans 15:7 (Pym 71, 7415). -/
def v0_379 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Omicron],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_379_pair : verseCount .Greek v0_379 = 71 ∧ verseTotal .Greek v0_379 = 7415 := ⟨rfl, rfl⟩

/-- Romans 15:8 (Pym 94, 9928). -/
def v0_380 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Epsilon, .Nu, .Eta, .Sigma, .Theta, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Beta, .Epsilon, .Beta, .Alpha, .Iota, .Omega, .Sigma, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Omega, .Nu]
  ]
theorem v0_380_pair : verseCount .Greek v0_380 = 94 ∧ verseTotal .Greek v0_380 = 9928 := ⟨rfl, rfl⟩

/-- Romans 15:9 (Pym 98, 10429). -/
def v0_381 : VerseOf .Greek := [
    [.Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Epsilon, .Lambda, .Epsilon, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Alpha, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Xi, .Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Psi, .Alpha, .Lambda, .Omega]
  ]
theorem v0_381_pair : verseCount .Greek v0_381 = 98 ∧ verseTotal .Greek v0_381 = 10429 := ⟨rfl, rfl⟩

/-- Romans 15:10 (Pym 43, 4493). -/
def v0_382 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Epsilon, .Upsilon, .Phi, .Rho, .Alpha, .Nu, .Theta, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_382_pair : verseCount .Greek v0_382 = 43 ∧ verseTotal .Greek v0_382 = 4493 := ⟨rfl, rfl⟩

/-- Romans 15:11 (Pym 68, 5840). -/
def v0_383 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Alpha, .Iota, .Nu, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Alpha, .Iota, .Nu, .Epsilon, .Sigma, .Alpha, .Tau, .Omega, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Lambda, .Alpha, .Omicron, .Iota]
  ]
theorem v0_383_pair : verseCount .Greek v0_383 = 68 ∧ verseTotal .Greek v0_383 = 5840 := ⟨rfl, rfl⟩

/-- Romans 15:12 (Pym 83, 7734). -/
def v0_384 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Eta, .Sigma, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Rho, .Iota, .Zeta, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Epsilon, .Sigma, .Sigma, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Nu, .Iota, .Sigma, .Tau, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Epsilon, .Lambda, .Pi, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_384_pair : verseCount .Greek v0_384 = 83 ∧ verseTotal .Greek v0_384 = 7734 := ⟨rfl, rfl⟩

/-- Romans 15:13 (Pym 115, 12146). -/
def v0_385 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Sigma, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Iota],
    [.Epsilon, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_385_pair : verseCount .Greek v0_385 = 115 ∧ verseTotal .Greek v0_385 = 12146 := ⟨rfl, rfl⟩

/-- Romans 15:14 (Pym 124, 15018). -/
def v0_386 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Pi, .Epsilon, .Iota, .Sigma, .Mu, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Mu, .Epsilon, .Sigma, .Tau, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omega, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Pi, .Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Nu, .Omicron, .Upsilon, .Theta, .Epsilon, .Tau, .Epsilon, .Iota, .Nu]
  ]
theorem v0_386_pair : verseCount .Greek v0_386 = 124 ∧ verseTotal .Greek v0_386 = 15018 := ⟨rfl, rfl⟩

/-- Romans 15:15 (Pym 88, 10189). -/
def v0_387 : VerseOf .Greek := [
    [.Tau, .Omicron, .Lambda, .Mu, .Eta, .Rho, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Rho, .Alpha, .Psi, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Mu, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Nu, .Alpha, .Mu, .Iota, .Mu, .Nu, .Eta, .Sigma, .Kappa, .Omega, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Theta, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_387_pair : verseCount .Greek v0_387 = 88 ∧ verseTotal .Greek v0_387 = 10189 := ⟨rfl, rfl⟩

/-- Romans 15:16 (Pym 136, 15575). -/
def v0_388 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Mu, .Epsilon],
    [.Lambda, .Epsilon, .Iota, .Tau, .Omicron, .Upsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Rho, .Gamma, .Omicron, .Upsilon, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Phi, .Omicron, .Rho, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Epsilon, .Upsilon, .Pi, .Rho, .Omicron, .Sigma, .Delta, .Epsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Gamma, .Iota, .Alpha, .Sigma, .Mu, .Epsilon, .Nu, .Eta],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Gamma, .Iota, .Omega]
  ]
theorem v0_388_pair : verseCount .Greek v0_388 = 136 ∧ verseTotal .Greek v0_388 = 15575 := ⟨rfl, rfl⟩

/-- Romans 15:17 (Pym 43, 7630). -/
def v0_389 : VerseOf .Greek := [
    [.Epsilon, .Chi, .Omega],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu]
  ]
theorem v0_389_pair : verseCount .Greek v0_389 = 43 ∧ verseTotal .Greek v0_389 = 7630 := ⟨rfl, rfl⟩

/-- Romans 15:18 (Pym 75, 10398). -/
def v0_390 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Lambda, .Mu, .Eta, .Sigma, .Omega],
    [.Tau, .Iota],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Omega, .Nu],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Iota, .Rho, .Gamma, .Alpha, .Sigma, .Alpha, .Tau, .Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Iota],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Kappa, .Omicron, .Eta, .Nu],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Gamma, .Omega]
  ]
theorem v0_390_pair : verseCount .Greek v0_390 = 75 ∧ verseTotal .Greek v0_390 = 10398 := ⟨rfl, rfl⟩

/-- Romans 15:19 (Pym 122, 15823). -/
def v0_391 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Epsilon, .Rho, .Alpha, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Mu, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Kappa, .Lambda, .Omega],
    [.Mu, .Epsilon, .Chi, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Lambda, .Lambda, .Upsilon, .Rho, .Iota, .Kappa, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Kappa, .Epsilon, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_391_pair : verseCount .Greek v0_391 = 122 ∧ verseTotal .Greek v0_391 = 15823 := ⟨rfl, rfl⟩

/-- Romans 15:20 (Pym 89, 10619). -/
def v0_392 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Phi, .Iota, .Lambda, .Omicron, .Tau, .Iota, .Mu, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Chi],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Omega, .Nu, .Omicron, .Mu, .Alpha, .Sigma, .Theta, .Eta],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Epsilon, .Pi],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Tau, .Rho, .Iota, .Omicron, .Nu],
    [.Theta, .Epsilon, .Mu, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Omega]
  ]
theorem v0_392_pair : verseCount .Greek v0_392 = 89 ∧ verseTotal .Greek v0_392 = 10619 := ⟨rfl, rfl⟩

/-- Romans 15:21 (Pym 75, 7609). -/
def v0_393 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu, .Eta, .Gamma, .Gamma, .Epsilon, .Lambda, .Eta],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Psi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Kappa, .Eta, .Kappa, .Omicron, .Alpha, .Sigma, .Iota, .Nu],
    [.Sigma, .Upsilon, .Nu, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_393_pair : verseCount .Greek v0_393 = 75 ∧ verseTotal .Greek v0_393 = 7609 := ⟨rfl, rfl⟩

/-- Romans 15:22 (Pym 41, 3295). -/
def v0_394 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Omicron, .Pi, .Tau, .Omicron, .Mu, .Eta, .Nu],
    [.Tau, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_394_pair : verseCount .Greek v0_394 = 41 ∧ verseTotal .Greek v0_394 = 3295 := ⟨rfl, rfl⟩

/-- Romans 15:23 (Pym 86, 11209). -/
def v0_395 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu, .Iota],
    [.Delta, .Epsilon],
    [.Mu, .Eta, .Kappa, .Epsilon, .Tau, .Iota],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Lambda, .Iota, .Mu, .Alpha, .Sigma, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Pi, .Omicron, .Theta, .Iota, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Iota, .Kappa, .Alpha, .Nu, .Omega, .Nu],
    [.Epsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_395_pair : verseCount .Greek v0_395 = 86 ∧ verseTotal .Greek v0_395 = 11209 := ⟨rfl, rfl⟩

/-- Romans 15:24 (Pym 117, 14838). -/
def v0_396 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Alpha, .Nu],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omega, .Mu, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Pi, .Alpha, .Nu, .Iota, .Alpha, .Nu],
    [.Epsilon, .Lambda, .Pi, .Iota, .Zeta, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Iota, .Alpha, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Alpha, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Phi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Pi, .Epsilon, .Mu, .Phi, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Mu, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Mu, .Pi, .Lambda, .Eta, .Sigma, .Theta, .Omega]
  ]
theorem v0_396_pair : verseCount .Greek v0_396 = 117 ∧ verseTotal .Greek v0_396 = 14838 := ⟨rfl, rfl⟩

/-- Romans 15:25 (Pym 46, 4253). -/
def v0_397 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omega, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_397_pair : verseCount .Greek v0_397 = 46 ∧ verseTotal .Greek v0_397 = 4253 := ⟨rfl, rfl⟩

/-- Romans 15:26 (Pym 89, 11436). -/
def v0_398 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Eta, .Sigma, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Alpha, .Kappa, .Epsilon, .Delta, .Omicron, .Nu, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Chi, .Alpha, .Iota, .Alpha],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Iota, .Alpha, .Nu],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Tau, .Omega, .Chi, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu]
  ]
theorem v0_398_pair : verseCount .Greek v0_398 = 89 ∧ verseTotal .Greek v0_398 = 11436 := ⟨rfl, rfl⟩

/-- Romans 15:27 (Pym 123, 13483). -/
def v0_399 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Eta, .Sigma, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Kappa, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota, .Kappa, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Iota, .Tau, .Omicron, .Upsilon, .Rho, .Gamma, .Eta, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_399_pair : verseCount .Greek v0_399 = 123 ∧ verseTotal .Greek v0_399 = 13483 := ⟨rfl, rfl⟩
