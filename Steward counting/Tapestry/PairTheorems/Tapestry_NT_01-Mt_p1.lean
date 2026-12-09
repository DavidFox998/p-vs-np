/-!
# The Tapestry — NT 01-Mt, part 1 of 3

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


/-- Matthew 1:1 (Pym 45, 6274). -/
def v0_0 : VerseOf .Greek := [
    [.Beta, .Iota, .Beta, .Lambda, .Omicron, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu]
  ]
theorem v0_0_pair : verseCount .Greek v0_0 = 45 ∧ verseTotal .Greek v0_0 = 6274 := ⟨rfl, rfl⟩

/-- Matthew 1:2 (Pym 92, 8598). -/
def v0_1 : VerseOf .Greek := [
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Sigma, .Alpha, .Alpha, .Kappa],
    [.Iota, .Sigma, .Alpha, .Alpha, .Kappa],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_1_pair : verseCount .Greek v0_1 = 92 ∧ verseTotal .Greek v0_1 = 8598 := ⟨rfl, rfl⟩

/-- Matthew 1:3 (Pym 92, 8388). -/
def v0_2 : VerseOf .Greek := [
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Phi, .Alpha, .Rho, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Zeta, .Alpha, .Rho, .Alpha],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Alpha, .Mu, .Alpha, .Rho],
    [.Phi, .Alpha, .Rho, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Rho, .Omega, .Mu],
    [.Epsilon, .Sigma, .Rho, .Omega, .Mu],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Alpha, .Mu]
  ]
theorem v0_2_pair : verseCount .Greek v0_2 = 92 ∧ verseTotal .Greek v0_2 = 8388 := ⟨rfl, rfl⟩

/-- Matthew 1:4 (Pym 82, 6500). -/
def v0_3 : VerseOf .Greek := [
    [.Alpha, .Rho, .Alpha, .Mu],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Mu, .Iota, .Nu, .Alpha, .Delta, .Alpha, .Beta],
    [.Alpha, .Mu, .Iota, .Nu, .Alpha, .Delta, .Alpha, .Beta],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Alpha, .Alpha, .Sigma, .Sigma, .Omega, .Nu],
    [.Nu, .Alpha, .Alpha, .Sigma, .Sigma, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Alpha, .Lambda, .Mu, .Omega, .Nu]
  ]
theorem v0_3_pair : verseCount .Greek v0_3 = 82 ∧ verseTotal .Greek v0_3 = 6500 := ⟨rfl, rfl⟩

/-- Matthew 1:5 (Pym 91, 8513). -/
def v0_4 : VerseOf .Greek := [
    [.Sigma, .Alpha, .Lambda, .Mu, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Beta, .Omicron, .Epsilon, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Rho, .Alpha, .Chi, .Alpha, .Beta],
    [.Beta, .Omicron, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Omega, .Beta, .Eta, .Delta],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Rho, .Omicron, .Upsilon, .Theta],
    [.Iota, .Omega, .Beta, .Eta, .Delta],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Epsilon, .Sigma, .Sigma, .Alpha, .Iota]
  ]
theorem v0_4_pair : verseCount .Greek v0_4 = 91 ∧ verseTotal .Greek v0_4 = 8513 := ⟨rfl, rfl⟩

/-- Matthew 1:6 (Pym 76, 7157). -/
def v0_5 : VerseOf .Greek := [
    [.Iota, .Epsilon, .Sigma, .Sigma, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Tau, .Omicron, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Alpha],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Omicron, .Lambda, .Omicron, .Mu, .Omega, .Nu, .Alpha],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_5_pair : verseCount .Greek v0_5 = 76 ∧ verseTotal .Greek v0_5 = 7157 := ⟨rfl, rfl⟩

/-- Matthew 1:7 (Pym 73, 4971). -/
def v0_6 : VerseOf .Greek := [
    [.Sigma, .Omicron, .Lambda, .Omicron, .Mu, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Rho, .Omicron, .Beta, .Omicron, .Alpha, .Mu],
    [.Rho, .Omicron, .Beta, .Omicron, .Alpha, .Mu],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Beta, .Iota, .Alpha],
    [.Alpha, .Beta, .Iota, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Sigma, .Alpha, .Phi]
  ]
theorem v0_6_pair : verseCount .Greek v0_6 = 73 ∧ verseTotal .Greek v0_6 = 4971 := ⟨rfl, rfl⟩

/-- Matthew 1:8 (Pym 75, 8781). -/
def v0_7 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Alpha, .Phi],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Omega, .Sigma, .Alpha, .Phi, .Alpha, .Tau],
    [.Iota, .Omega, .Sigma, .Alpha, .Phi, .Alpha, .Tau],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Omega, .Rho, .Alpha, .Mu],
    [.Iota, .Omega, .Rho, .Alpha, .Mu],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Zeta, .Iota, .Alpha, .Nu]
  ]
theorem v0_7_pair : verseCount .Greek v0_7 = 75 ∧ verseTotal .Greek v0_7 = 8781 := ⟨rfl, rfl⟩

/-- Matthew 1:9 (Pym 74, 5741). -/
def v0_8 : VerseOf .Greek := [
    [.Omicron, .Zeta, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Omega, .Alpha, .Theta, .Alpha, .Mu],
    [.Iota, .Omega, .Alpha, .Theta, .Alpha, .Mu],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Chi, .Alpha, .Zeta],
    [.Alpha, .Chi, .Alpha, .Zeta],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Zeta, .Epsilon, .Kappa, .Iota, .Alpha, .Nu]
  ]
theorem v0_8_pair : verseCount .Greek v0_8 = 74 ∧ verseTotal .Greek v0_8 = 5741 := ⟨rfl, rfl⟩

/-- Matthew 1:10 (Pym 78, 7016). -/
def v0_9 : VerseOf .Greek := [
    [.Epsilon, .Zeta, .Epsilon, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Alpha, .Nu, .Alpha, .Sigma, .Sigma, .Eta],
    [.Mu, .Alpha, .Nu, .Alpha, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Mu, .Omega, .SigmaFinal],
    [.Alpha, .Mu, .Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Omega, .Sigma, .Iota, .Alpha, .Nu]
  ]
theorem v0_9_pair : verseCount .Greek v0_9 = 78 ∧ verseTotal .Greek v0_9 = 7016 := ⟨rfl, rfl⟩

/-- Matthew 1:11 (Pym 74, 9223). -/
def v0_10 : VerseOf .Greek := [
    [.Iota, .Omega, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Epsilon, .Chi, .Omicron, .Nu, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Omicron, .Iota, .Kappa, .Epsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Beta, .Alpha, .Beta, .Upsilon, .Lambda, .Omega, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_10_pair : verseCount .Greek v0_10 = 74 ∧ verseTotal .Greek v0_10 = 9223 := ⟨rfl, rfl⟩

/-- Matthew 1:12 (Pym 88, 6391). -/
def v0_11 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Mu, .Epsilon, .Tau, .Omicron, .Iota, .Kappa, .Epsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Beta, .Alpha, .Beta, .Upsilon, .Lambda, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Iota, .Epsilon, .Chi, .Omicron, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Alpha, .Lambda, .Alpha, .Theta, .Iota, .Eta, .Lambda],
    [.Sigma, .Alpha, .Lambda, .Alpha, .Theta, .Iota, .Eta, .Lambda],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Zeta, .Omicron, .Rho, .Omicron, .Beta, .Alpha, .Beta, .Epsilon, .Lambda]
  ]
theorem v0_11_pair : verseCount .Greek v0_11 = 88 ∧ verseTotal .Greek v0_11 = 6391 := ⟨rfl, rfl⟩

/-- Matthew 1:13 (Pym 81, 4816). -/
def v0_12 : VerseOf .Greek := [
    [.Zeta, .Omicron, .Rho, .Omicron, .Beta, .Alpha, .Beta, .Epsilon, .Lambda],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Beta, .Iota, .Omicron, .Upsilon, .Delta],
    [.Alpha, .Beta, .Iota, .Omicron, .Upsilon, .Delta],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Iota, .Alpha, .Kappa, .Iota, .Mu],
    [.Epsilon, .Lambda, .Iota, .Alpha, .Kappa, .Iota, .Mu],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Zeta, .Omega, .Rho]
  ]
theorem v0_12_pair : verseCount .Greek v0_12 = 81 ∧ verseTotal .Greek v0_12 = 4816 := ⟨rfl, rfl⟩

/-- Matthew 1:14 (Pym 70, 7194). -/
def v0_13 : VerseOf .Greek := [
    [.Alpha, .Zeta, .Omega, .Rho],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Alpha, .Delta, .Omega, .Kappa],
    [.Sigma, .Alpha, .Delta, .Omega, .Kappa],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Chi, .Iota, .Mu],
    [.Alpha, .Chi, .Iota, .Mu],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Iota, .Omicron, .Upsilon, .Delta]
  ]
theorem v0_13_pair : verseCount .Greek v0_13 = 70 ∧ verseTotal .Greek v0_13 = 7194 := ⟨rfl, rfl⟩

/-- Matthew 1:15 (Pym 79, 4867). -/
def v0_14 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Iota, .Omicron, .Upsilon, .Delta],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Alpha, .Zeta, .Alpha, .Rho],
    [.Epsilon, .Lambda, .Epsilon, .Alpha, .Zeta, .Alpha, .Rho],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Alpha, .Tau, .Theta, .Alpha, .Nu],
    [.Mu, .Alpha, .Tau, .Theta, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta]
  ]
theorem v0_14_pair : verseCount .Greek v0_14 = 79 ∧ verseTotal .Greek v0_14 = 4867 := ⟨rfl, rfl⟩

/-- Matthew 1:16 (Pym 73, 7406). -/
def v0_15 : VerseOf .Greek := [
    [.Iota, .Alpha, .Kappa, .Omega, .Beta],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Omega, .Sigma, .Eta, .Phi],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Eta, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Theta, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_15_pair : verseCount .Greek v0_15 = 73 ∧ verseTotal .Greek v0_15 = 7406 := ⟨rfl, rfl⟩

/-- Matthew 1:17 (Pym 166, 17053). -/
def v0_16 : VerseOf .Greek := [
    [.Pi, .Alpha, .Sigma, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Iota],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha, .Iota],
    [.Delta, .Epsilon, .Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Omicron, .Iota, .Kappa, .Epsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Beta, .Alpha, .Beta, .Upsilon, .Lambda, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha, .Iota],
    [.Delta, .Epsilon, .Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Omicron, .Iota, .Kappa, .Epsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Beta, .Alpha, .Beta, .Upsilon, .Lambda, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha, .Iota],
    [.Delta, .Epsilon, .Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Epsilon, .SigmaFinal]
  ]
theorem v0_16_pair : verseCount .Greek v0_16 = 166 ∧ verseTotal .Greek v0_16 = 17053 := ⟨rfl, rfl⟩

/-- Matthew 1:18 (Pym 128, 18763). -/
def v0_17 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Eta],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Eta, .Nu],
    [.Mu, .Nu, .Eta, .Sigma, .Tau, .Epsilon, .Upsilon, .Theta, .Epsilon, .Iota, .Sigma, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omega],
    [.Iota, .Omega, .Sigma, .Eta, .Phi],
    [.Pi, .Rho, .Iota, .Nu],
    [.Eta],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Gamma, .Alpha, .Sigma, .Tau, .Rho, .Iota],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Epsilon, .Kappa],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_17_pair : verseCount .Greek v0_17 = 128 ∧ verseTotal .Greek v0_17 = 18763 := ⟨rfl, rfl⟩

/-- Matthew 1:19 (Pym 78, 8370). -/
def v0_18 : VerseOf .Greek := [
    [.Iota, .Omega, .Sigma, .Eta, .Phi],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Theta, .Epsilon, .Lambda, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Delta, .Epsilon, .Iota, .Gamma, .Mu, .Alpha, .Tau, .Iota, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Beta, .Omicron, .Upsilon, .Lambda, .Eta, .Theta, .Eta],
    [.Lambda, .Alpha, .Theta, .Rho, .Alpha],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v0_18_pair : verseCount .Greek v0_18 = 78 ∧ verseTotal .Greek v0_18 = 8370 := ⟨rfl, rfl⟩

/-- Matthew 1:20 (Pym 154, 17714). -/
def v0_19 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Theta, .Upsilon, .Mu, .Eta, .Theta, .Epsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau],
    [.Omicron, .Nu, .Alpha, .Rho],
    [.Epsilon, .Phi, .Alpha, .Nu, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Iota, .Omega, .Sigma, .Eta, .Phi],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Mu, .Eta],
    [.Phi, .Omicron, .Beta, .Eta, .Theta, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Nu],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Gamma, .Epsilon, .Nu, .Nu, .Eta, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_19_pair : verseCount .Greek v0_19 = 154 ∧ verseTotal .Greek v0_19 = 17714 := ⟨rfl, rfl⟩

/-- Matthew 1:21 (Pym 86, 12418). -/
def v0_20 : VerseOf .Greek := [
    [.Tau, .Epsilon, .Xi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Sigma, .Omega, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_20_pair : verseCount .Greek v0_20 = 86 ∧ verseTotal .Greek v0_20 = 12418 := ⟨rfl, rfl⟩

/-- Matthew 1:22 (Pym 66, 7784). -/
def v0_21 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Rho, .Eta, .Theta, .Epsilon, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_21_pair : verseCount .Greek v0_21 = 66 ∧ verseTotal .Greek v0_21 = 7784 := ⟨rfl, rfl⟩

/-- Matthew 1:23 (Pym 107, 9319). -/
def v0_22 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Eta],
    [.Pi, .Alpha, .Rho, .Theta, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Gamma, .Alpha, .Sigma, .Tau, .Rho, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Epsilon, .Xi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Mu, .Mu, .Alpha, .Nu, .Omicron, .Upsilon, .Eta, .Lambda],
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Epsilon, .Theta, .Epsilon, .Rho, .Mu, .Eta, .Nu, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Mu, .Epsilon, .Theta],
    [.Eta, .Mu, .Omega, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal]
  ]
theorem v0_22_pair : verseCount .Greek v0_22 = 107 ∧ verseTotal .Greek v0_22 = 9319 := ⟨rfl, rfl⟩

/-- Matthew 1:24 (Pym 92, 11356). -/
def v0_23 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Omega, .Sigma, .Eta, .Phi],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Tau, .Alpha, .Xi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_23_pair : verseCount .Greek v0_23 = 92 ∧ verseTotal .Greek v0_23 = 11356 := ⟨rfl, rfl⟩

/-- Matthew 1:25 (Pym 64, 7670). -/
def v0_24 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Epsilon, .Tau, .Epsilon, .Kappa, .Epsilon, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu]
  ]
theorem v0_24_pair : verseCount .Greek v0_24 = 64 ∧ verseTotal .Greek v0_24 = 7670 := ⟨rfl, rfl⟩

/-- Matthew 2:1 (Pym 111, 11330). -/
def v0_25 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Nu, .Nu, .Eta, .Theta, .Epsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Beta, .Eta, .Theta, .Lambda, .Epsilon, .Epsilon, .Mu],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Rho, .Omega, .Delta, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Gamma, .Omicron, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Alpha, .Nu, .Alpha, .Tau, .Omicron, .Lambda, .Omega, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Nu, .Tau, .Omicron],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha]
  ]
theorem v0_25_pair : verseCount .Greek v0_25 = 111 ∧ verseTotal .Greek v0_25 = 11330 := ⟨rfl, rfl⟩

/-- Matthew 2:2 (Pym 103, 12512). -/
def v0_26 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Tau, .Epsilon, .Chi, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Epsilon, .Iota, .Delta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Sigma, .Tau, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Nu, .Alpha, .Tau, .Omicron, .Lambda, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_26_pair : verseCount .Greek v0_26 = 103 ∧ verseTotal .Greek v0_26 = 12512 := ⟨rfl, rfl⟩

/-- Matthew 2:3 (Pym 57, 6718). -/
def v0_27 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Eta, .Rho, .Omega, .Delta, .Eta, .SigmaFinal],
    [.Epsilon, .Tau, .Alpha, .Rho, .Alpha, .Chi, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_27_pair : verseCount .Greek v0_27 = 57 ∧ verseTotal .Greek v0_27 = 6718 := ⟨rfl, rfl⟩

/-- Matthew 2:4 (Pym 88, 11396). -/
def v0_28 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Alpha, .Gamma, .Omega, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Upsilon, .Nu, .Theta, .Alpha, .Nu, .Epsilon, .Tau, .Omicron],
    [.Pi, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Upsilon],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Nu, .Alpha, .Tau, .Alpha, .Iota]
  ]
theorem v0_28_pair : verseCount .Greek v0_28 = 88 ∧ verseTotal .Greek v0_28 = 11396 := ⟨rfl, rfl⟩

/-- Matthew 2:5 (Pym 64, 7784). -/
def v0_29 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Nu],
    [.Beta, .Eta, .Theta, .Lambda, .Epsilon, .Epsilon, .Mu],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_29_pair : verseCount .Greek v0_29 = 64 ∧ verseTotal .Greek v0_29 = 7784 := ⟨rfl, rfl⟩

/-- Matthew 2:6 (Pym 115, 10978). -/
def v0_30 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Beta, .Eta, .Theta, .Lambda, .Epsilon, .Epsilon, .Mu],
    [.Gamma, .Eta],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha],
    [.Omicron, .Upsilon, .Delta, .Alpha, .Mu, .Omega, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Chi, .Iota, .Sigma, .Tau, .Eta],
    [.Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Eta, .Gamma, .Epsilon, .Mu, .Omicron, .Sigma, .Iota, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha],
    [.Epsilon, .Kappa],
    [.Sigma, .Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Eta, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Mu, .Alpha, .Nu, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda]
  ]
theorem v0_30_pair : verseCount .Greek v0_30 = 115 ∧ verseTotal .Greek v0_30 = 10978 := ⟨rfl, rfl⟩

/-- Matthew 2:7 (Pym 78, 11206). -/
def v0_31 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Eta, .Rho, .Omega, .Delta, .Eta, .SigmaFinal],
    [.Lambda, .Alpha, .Theta, .Rho, .Alpha],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta, .Kappa, .Rho, .Iota, .Beta, .Omega, .Sigma, .Epsilon, .Nu],
    [.Pi, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Phi, .Alpha, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Alpha, .Sigma, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v0_31_pair : verseCount .Greek v0_31 = 78 ∧ verseTotal .Greek v0_31 = 11206 := ⟨rfl, rfl⟩

/-- Matthew 2:8 (Pym 124, 15485). -/
def v0_32 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Beta, .Eta, .Theta, .Lambda, .Epsilon, .Epsilon, .Mu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Tau, .Alpha, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Kappa, .Rho, .Iota, .Beta, .Omega, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Upsilon, .Rho, .Eta, .Tau, .Epsilon],
    [.Alpha, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Tau, .Epsilon],
    [.Mu, .Omicron, .Iota],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_32_pair : verseCount .Greek v0_32 = 124 ∧ verseTotal .Greek v0_32 = 15485 := ⟨rfl, rfl⟩

/-- Matthew 2:9 (Pym 112, 12726). -/
def v0_33 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Omicron],
    [.Alpha, .Sigma, .Tau, .Eta, .Rho],
    [.Omicron, .Nu],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Nu, .Alpha, .Tau, .Omicron, .Lambda, .Eta],
    [.Pi, .Rho, .Omicron, .Eta, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Theta, .Eta],
    [.Epsilon, .Pi, .Alpha, .Nu, .Omega],
    [.Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Nu]
  ]
theorem v0_33_pair : verseCount .Greek v0_33 = 112 ∧ verseTotal .Greek v0_33 = 12726 := ⟨rfl, rfl⟩

/-- Matthew 2:10 (Pym 44, 4404). -/
def v0_34 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Sigma, .Tau, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Chi, .Alpha, .Rho, .Eta, .Sigma, .Alpha, .Nu],
    [.Chi, .Alpha, .Rho, .Alpha, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .Nu],
    [.Sigma, .Phi, .Omicron, .Delta, .Rho, .Alpha]
  ]
theorem v0_34_pair : verseCount .Greek v0_34 = 44 ∧ verseTotal .Greek v0_34 = 4404 := ⟨rfl, rfl⟩

/-- Matthew 2:11 (Pym 164, 19105). -/
def v0_35 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Omicron, .Iota, .Xi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Theta, .Eta, .Sigma, .Alpha, .Upsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Omega, .Rho, .Alpha],
    [.Chi, .Rho, .Upsilon, .Sigma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Iota, .Beta, .Alpha, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Mu, .Upsilon, .Rho, .Nu, .Alpha, .Nu]
  ]
theorem v0_35_pair : verseCount .Greek v0_35 = 164 ∧ verseTotal .Greek v0_35 = 19105 := ⟨rfl, rfl⟩

/-- Matthew 2:12 (Pym 82, 11010). -/
def v0_36 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Rho, .Eta, .Mu, .Alpha, .Tau, .Iota, .Sigma, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau],
    [.Omicron, .Nu, .Alpha, .Rho],
    [.Mu, .Eta],
    [.Alpha, .Nu, .Alpha, .Kappa, .Alpha, .Mu, .Psi, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Rho, .Omega, .Delta, .Eta, .Nu],
    [.Delta, .Iota],
    [.Alpha, .Lambda, .Lambda, .Eta, .SigmaFinal],
    [.Omicron, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Epsilon, .Chi, .Omega, .Rho, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Chi, .Omega, .Rho, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_36_pair : verseCount .Greek v0_36 = 82 ∧ verseTotal .Greek v0_36 = 11010 := ⟨rfl, rfl⟩

/-- Matthew 2:13 (Pym 193, 23269). -/
def v0_37 : VerseOf .Greek := [
    [.Alpha, .Nu, .Alpha, .Chi, .Omega, .Rho, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Phi, .Alpha, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau],
    [.Omicron, .Nu, .Alpha, .Rho],
    [.Tau, .Omega],
    [.Iota, .Omega, .Sigma, .Eta, .Phi],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Beta, .Epsilon],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Epsilon, .Upsilon, .Gamma, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Iota, .Gamma, .Upsilon, .Pi, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Sigma, .Theta, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Nu],
    [.Epsilon, .Iota, .Pi, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Eta, .Rho, .Omega, .Delta, .Eta, .SigmaFinal],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron]
  ]
theorem v0_37_pair : verseCount .Greek v0_37 = 193 ∧ verseTotal .Greek v0_37 = 23269 := ⟨rfl, rfl⟩

/-- Matthew 2:14 (Pym 75, 7268). -/
def v0_38 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Alpha, .Beta, .Epsilon],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Chi, .Omega, .Rho, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Iota, .Gamma, .Upsilon, .Pi, .Tau, .Omicron, .Nu]
  ]
theorem v0_38_pair : verseCount .Greek v0_38 = 75 ∧ verseTotal .Greek v0_38 = 7268 := ⟨rfl, rfl⟩

/-- Matthew 2:15 (Pym 104, 13552). -/
def v0_39 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Eta, .Rho, .Omega, .Delta, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Rho, .Eta, .Theta, .Epsilon, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Alpha, .Iota, .Gamma, .Upsilon, .Pi, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_39_pair : verseCount .Greek v0_39 = 104 ∧ verseTotal .Greek v0_39 = 13552 := ⟨rfl, rfl⟩

/-- Matthew 2:16 (Pym 178, 22910). -/
def v0_40 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Eta, .Rho, .Omega, .Delta, .Eta, .SigmaFinal],
    [.Iota, .Delta, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu, .Epsilon, .Pi, .Alpha, .Iota, .Chi, .Theta, .Eta],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Gamma, .Omega, .Nu],
    [.Epsilon, .Theta, .Upsilon, .Mu, .Omega, .Theta, .Eta],
    [.Lambda, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Iota, .Delta, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Beta, .Eta, .Theta, .Lambda, .Epsilon, .Epsilon, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Rho, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Delta, .Iota, .Epsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Omega, .Tau, .Epsilon, .Rho, .Omega],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Omicron, .Nu],
    [.Eta, .Kappa, .Rho, .Iota, .Beta, .Omega, .Sigma, .Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Gamma, .Omega, .Nu]
  ]
theorem v0_40_pair : verseCount .Greek v0_40 = 178 ∧ verseTotal .Greek v0_40 = 22910 := ⟨rfl, rfl⟩

/-- Matthew 2:17 (Pym 49, 5938). -/
def v0_41 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Rho, .Eta, .Theta, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Mu, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_41_pair : verseCount .Greek v0_41 = 49 ∧ verseTotal .Greek v0_41 = 5938 := ⟨rfl, rfl⟩

/-- Matthew 2:18 (Pym 100, 9883). -/
def v0_42 : VerseOf .Greek := [
    [.Phi, .Omega, .Nu, .Eta],
    [.Epsilon, .Nu],
    [.Rho, .Alpha, .Mu, .Alpha],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Theta, .Eta],
    [.Kappa, .Lambda, .Alpha, .Upsilon, .Theta, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Delta, .Upsilon, .Rho, .Mu, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Upsilon, .SigmaFinal],
    [.Rho, .Alpha, .Chi, .Eta, .Lambda],
    [.Kappa, .Lambda, .Alpha, .Iota, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Theta, .Epsilon, .Lambda, .Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v0_42_pair : verseCount .Greek v0_42 = 100 ∧ verseTotal .Greek v0_42 = 9883 := ⟨rfl, rfl⟩

/-- Matthew 2:19 (Pym 72, 11512). -/
def v0_43 : VerseOf .Greek := [
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Tau, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Eta, .Rho, .Omega, .Delta, .Omicron, .Upsilon],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Phi, .Alpha, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau],
    [.Omicron, .Nu, .Alpha, .Rho],
    [.Tau, .Omega],
    [.Iota, .Omega, .Sigma, .Eta, .Phi],
    [.Epsilon, .Nu],
    [.Alpha, .Iota, .Gamma, .Upsilon, .Pi, .Tau, .Omega]
  ]
theorem v0_43_pair : verseCount .Greek v0_43 = 72 ∧ verseTotal .Greek v0_43 = 11512 := ⟨rfl, rfl⟩

/-- Matthew 2:20 (Pym 111, 11473). -/
def v0_44 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Beta, .Epsilon],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Eta, .Nu],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Tau, .Epsilon, .Theta, .Nu, .Eta, .Kappa, .Alpha, .Sigma, .Iota, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Iota],
    [.Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_44_pair : verseCount .Greek v0_44 = 111 ∧ verseTotal .Greek v0_44 = 11473 := ⟨rfl, rfl⟩

/-- Matthew 2:21 (Pym 68, 4222). -/
def v0_45 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Alpha, .Beta, .Epsilon],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Eta, .Nu],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda]
  ]
theorem v0_45_pair : verseCount .Greek v0_45 = 68 ∧ verseTotal .Greek v0_45 = 4222 := ⟨rfl, rfl⟩

/-- Matthew 2:22 (Pym 135, 14738). -/
def v0_46 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Rho, .Chi, .Epsilon, .Lambda, .Alpha, .Omicron, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .Epsilon, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Rho, .Omega, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Phi, .Omicron, .Beta, .Eta, .Theta, .Eta],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Chi, .Rho, .Eta, .Mu, .Alpha, .Tau, .Iota, .Sigma, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Tau],
    [.Omicron, .Nu, .Alpha, .Rho],
    [.Alpha, .Nu, .Epsilon, .Chi, .Omega, .Rho, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Mu, .Epsilon, .Rho, .Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_46_pair : verseCount .Greek v0_46 = 135 ∧ verseTotal .Greek v0_46 = 14738 := ⟨rfl, rfl⟩

/-- Matthew 2:23 (Pym 95, 11519). -/
def v0_47 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Omega, .Kappa, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Nu, .Alpha, .Zeta, .Alpha, .Rho, .Epsilon, .Tau],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Rho, .Eta, .Theta, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Nu, .Alpha, .Zeta, .Omega, .Rho, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_47_pair : verseCount .Greek v0_47 = 95 ∧ verseTotal .Greek v0_47 = 11519 := ⟨rfl, rfl⟩

/-- Matthew 3:1 (Pym 79, 8389). -/
def v0_48 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Omicron],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Rho, .Eta, .Mu, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_48_pair : verseCount .Greek v0_48 = 79 ∧ verseTotal .Greek v0_48 = 8389 := ⟨rfl, rfl⟩

/-- Matthew 3:2 (Pym 47, 4796). -/
def v0_49 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Eta, .Gamma, .Gamma, .Iota, .Kappa, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu]
  ]
theorem v0_49_pair : verseCount .Greek v0_49 = 47 ∧ verseTotal .Greek v0_49 = 4796 := ⟨rfl, rfl⟩

/-- Matthew 3:3 (Pym 120, 16355). -/
def v0_50 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Rho, .Eta, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Eta, .Sigma, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta],
    [.Beta, .Omicron, .Omega, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Rho, .Eta, .Mu, .Omega],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Tau, .Rho, .Iota, .Beta, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_50_pair : verseCount .Greek v0_50 = 120 ∧ verseTotal .Greek v0_50 = 16355 := ⟨rfl, rfl⟩

/-- Matthew 3:4 (Pym 119, 14832). -/
def v0_51 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Chi, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Nu, .Delta, .Upsilon, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Rho, .Iota, .Chi, .Omega, .Nu],
    [.Kappa, .Alpha, .Mu, .Eta, .Lambda, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Zeta, .Omega, .Nu, .Eta, .Nu],
    [.Delta, .Epsilon, .Rho, .Mu, .Alpha, .Tau, .Iota, .Nu, .Eta, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Sigma, .Phi, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta],
    [.Delta, .Epsilon],
    [.Tau, .Rho, .Omicron, .Phi, .Eta],
    [.Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Kappa, .Rho, .Iota, .Delta, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Lambda, .Iota],
    [.Alpha, .Gamma, .Rho, .Iota, .Omicron, .Nu]
  ]
theorem v0_51_pair : verseCount .Greek v0_51 = 119 ∧ verseTotal .Greek v0_51 = 14832 := ⟨rfl, rfl⟩

/-- Matthew 3:5 (Pym 77, 8550). -/
def v0_52 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Xi, .Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Eta],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Eta],
    [.Pi, .Epsilon, .Rho, .Iota, .Chi, .Omega, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Omicron, .Rho, .Delta, .Alpha, .Nu, .Omicron, .Upsilon]
  ]
theorem v0_52_pair : verseCount .Greek v0_52 = 77 ∧ verseTotal .Greek v0_52 = 8550 := ⟨rfl, rfl⟩

/-- Matthew 3:6 (Pym 69, 8964). -/
def v0_53 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Alpha, .Pi, .Tau, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Omicron, .Rho, .Delta, .Alpha, .Nu, .Eta],
    [.Pi, .Omicron, .Tau, .Alpha, .Mu, .Omega],
    [.Upsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_53_pair : verseCount .Greek v0_53 = 69 ∧ verseTotal .Greek v0_53 = 8964 := ⟨rfl, rfl⟩

/-- Matthew 3:7 (Pym 136, 17704). -/
def v0_54 : VerseOf .Greek := [
    [.Iota, .Delta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Alpha, .Delta, .Delta, .Omicron, .Upsilon, .Kappa, .Alpha, .Iota, .Omega, .Nu],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Nu, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Chi, .Iota, .Delta, .Nu, .Omega, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Delta, .Epsilon, .Iota, .Xi, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Phi, .Upsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Omicron, .Rho, .Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_54_pair : verseCount .Greek v0_54 = 136 ∧ verseTotal .Greek v0_54 = 17704 := ⟨rfl, rfl⟩

/-- Matthew 3:8 (Pym 34, 2891). -/
def v0_55 : VerseOf .Greek := [
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Alpha, .Xi, .Iota, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_55_pair : verseCount .Greek v0_55 = 34 ∧ verseTotal .Greek v0_55 = 2891 := ⟨rfl, rfl⟩

/-- Matthew 3:9 (Pym 109, 12183). -/
def v0_56 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Delta, .Omicron, .Xi, .Eta, .Tau, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Lambda, .Iota, .Theta, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Alpha, .Iota],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Tau, .Omega],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu]
  ]
theorem v0_56_pair : verseCount .Greek v0_56 = 109 ∧ verseTotal .Greek v0_56 = 12183 := ⟨rfl, rfl⟩

/-- Matthew 3:10 (Pym 98, 7821). -/
def v0_57 : VerseOf .Greek := [
    [.Eta, .Delta, .Eta],
    [.Delta, .Epsilon],
    [.Eta],
    [.Alpha, .Xi, .Iota, .Nu, .Eta],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Rho, .Iota, .Zeta, .Alpha, .Nu],
    [.Tau, .Omega, .Nu],
    [.Delta, .Epsilon, .Nu, .Delta, .Rho, .Omega, .Nu],
    [.Kappa, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Delta, .Epsilon, .Nu, .Delta, .Rho, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Omicron, .Pi, .Tau, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Upsilon, .Rho],
    [.Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_57_pair : verseCount .Greek v0_57 = 98 ∧ verseTotal .Greek v0_57 = 7821 := ⟨rfl, rfl⟩

/-- Matthew 3:11 (Pym 147, 18167). -/
def v0_58 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Mu, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Zeta, .Omega],
    [.Epsilon, .Nu],
    [.Upsilon, .Delta, .Alpha, .Tau, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Iota, .Alpha, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Iota, .Sigma, .Chi, .Upsilon, .Rho, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Iota, .Kappa, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Alpha],
    [.Upsilon, .Pi, .Omicron, .Delta, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Beta, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Gamma, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Upsilon, .Rho, .Iota]
  ]
theorem v0_58_pair : verseCount .Greek v0_58 = 147 ∧ verseTotal .Greek v0_58 = 18167 := ⟨rfl, rfl⟩

/-- Matthew 3:12 (Pym 118, 15065). -/
def v0_59 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Pi, .Tau, .Upsilon, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Chi, .Epsilon, .Iota, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Epsilon, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Lambda, .Omega, .Nu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Xi, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Iota, .Tau, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Pi, .Omicron, .Theta, .Eta, .Kappa, .Eta, .Nu],
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Chi, .Upsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Alpha, .Upsilon, .Sigma, .Epsilon, .Iota],
    [.Pi, .Upsilon, .Rho, .Iota],
    [.Alpha, .Sigma, .Beta, .Epsilon, .Sigma, .Tau, .Omega]
  ]
theorem v0_59_pair : verseCount .Greek v0_59 = 118 ∧ verseTotal .Greek v0_59 = 15065 := ⟨rfl, rfl⟩

/-- Matthew 3:13 (Pym 86, 8878). -/
def v0_60 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Omicron, .Rho, .Delta, .Alpha, .Nu, .Eta, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Upsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_60_pair : verseCount .Greek v0_60 = 86 ∧ verseTotal .Greek v0_60 = 8878 := ⟨rfl, rfl⟩

/-- Matthew 3:14 (Pym 73, 10940). -/
def v0_61 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Kappa, .Omega, .Lambda, .Upsilon, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omega],
    [.Upsilon, .Pi, .Omicron],
    [.Sigma, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Epsilon, .Rho, .Chi, .Eta],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon]
  ]
theorem v0_61_pair : verseCount .Greek v0_61 = 73 ∧ verseTotal .Greek v0_61 = 10940 := ⟨rfl, rfl⟩

/-- Matthew 3:15 (Pym 104, 11601). -/
def v0_62 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Phi, .Epsilon, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Rho, .Epsilon, .Pi, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Sigma, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Phi, .Iota, .Eta, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_62_pair : verseCount .Greek v0_62 = 104 ∧ verseTotal .Greek v0_62 = 11601 := ⟨rfl, rfl⟩

/-- Matthew 3:16 (Pym 125, 13219). -/
def v0_63 : VerseOf .Greek := [
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Eta, .Nu, .Epsilon, .Omega, .Chi, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Nu],
    [.Omega, .Sigma, .Epsilon, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Tau, .Epsilon, .Rho, .Alpha, .Nu],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_63_pair : verseCount .Greek v0_63 = 125 ∧ verseTotal .Greek v0_63 = 13219 := ⟨rfl, rfl⟩

/-- Matthew 3:17 (Pym 68, 10389). -/
def v0_64 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Phi, .Omega, .Nu, .Eta],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omega],
    [.Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Eta, .Sigma, .Alpha]
  ]
theorem v0_64_pair : verseCount .Greek v0_64 = 68 ∧ verseTotal .Greek v0_64 = 10389 := ⟨rfl, rfl⟩

/-- Matthew 4:1 (Pym 69, 8002). -/
def v0_65 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Eta, .Chi, .Theta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Rho, .Eta, .Mu, .Omicron, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .Upsilon]
  ]
theorem v0_65_pair : verseCount .Greek v0_65 = 69 ∧ verseTotal .Greek v0_65 = 8002 := ⟨rfl, rfl⟩

/-- Matthew 4:2 (Pym 67, 6786). -/
def v0_66 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Eta, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Epsilon, .Rho, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Kappa, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Epsilon, .Rho, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Nu, .Alpha, .Sigma, .Epsilon, .Nu]
  ]
theorem v0_66_pair : verseCount .Greek v0_66 = 67 ∧ verseTotal .Greek v0_66 = 6786 := ⟨rfl, rfl⟩

/-- Matthew 4:3 (Pym 77, 9033). -/
def v0_67 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Omicron],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Zeta, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Omicron, .Iota],
    [.Lambda, .Iota, .Theta, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Alpha, .Rho, .Tau, .Omicron, .Iota],
    [.Gamma, .Epsilon, .Nu, .Omega, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_67_pair : verseCount .Greek v0_67 = 77 ∧ verseTotal .Greek v0_67 = 9033 := ⟨rfl, rfl⟩

/-- Matthew 4:4 (Pym 100, 10265). -/
def v0_68 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi],
    [.Alpha, .Rho, .Tau, .Omega],
    [.Mu, .Omicron, .Nu, .Omega],
    [.Zeta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Iota],
    [.Epsilon, .Kappa, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omega],
    [.Delta, .Iota, .Alpha],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_68_pair : verseCount .Greek v0_68 = 100 ∧ verseTotal .Greek v0_68 = 10265 := ⟨rfl, rfl⟩

/-- Matthew 4:5 (Pym 83, 7610). -/
def v0_69 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Iota, .Alpha, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Tau, .Epsilon, .Rho, .Upsilon, .Gamma, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon]
  ]
theorem v0_69_pair : verseCount .Greek v0_69 = 83 ∧ verseTotal .Greek v0_69 = 7610 := ⟨rfl, rfl⟩

/-- Matthew 4:6 (Pym 146, 16917). -/
def v0_70 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Lambda, .Epsilon],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Omega],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Chi, .Epsilon, .Iota, .Rho, .Omega, .Nu],
    [.Alpha, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Sigma, .Epsilon],
    [.Mu, .Eta, .Pi, .Omicron, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Omicron, .Psi, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Lambda, .Iota, .Theta, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Delta, .Alpha],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_70_pair : verseCount .Greek v0_70 = 146 ∧ verseTotal .Greek v0_70 = 16917 := ⟨rfl, rfl⟩

/-- Matthew 4:7 (Pym 58, 6646). -/
def v0_71 : VerseOf .Greek := [
    [.Epsilon, .Phi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Kappa, .Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_71_pair : verseCount .Greek v0_71 = 58 ∧ verseTotal .Greek v0_71 = 6646 := ⟨rfl, rfl⟩

/-- Matthew 4:8 (Pym 106, 11192). -/
def v0_72 : VerseOf .Greek := [
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Psi, .Eta, .Lambda, .Omicron, .Nu],
    [.Lambda, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Iota, .Kappa, .Nu, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Alpha, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_72_pair : verseCount .Greek v0_72 = 106 ∧ verseTotal .Greek v0_72 = 11192 := ⟨rfl, rfl⟩

/-- Matthew 4:9 (Pym 51, 7847). -/
def v0_73 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Sigma, .Omicron, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Delta, .Omega, .Sigma, .Omega],
    [.Epsilon, .Alpha, .Nu],
    [.Pi, .Epsilon, .Sigma, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Eta, .SigmaFinal],
    [.Mu, .Omicron, .Iota]
  ]
theorem v0_73_pair : verseCount .Greek v0_73 = 51 ∧ verseTotal .Greek v0_73 = 7847 := ⟨rfl, rfl⟩

/-- Matthew 4:10 (Pym 92, 11796). -/
def v0_74 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Mu, .Omicron, .Nu, .Omega],
    [.Lambda, .Alpha, .Tau, .Rho, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_74_pair : verseCount .Greek v0_74 = 92 ∧ verseTotal .Greek v0_74 = 11796 := ⟨rfl, rfl⟩

/-- Matthew 4:11 (Pym 64, 6200). -/
def v0_75 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Phi, .Iota, .Eta, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Eta, .Kappa, .Omicron, .Nu, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_75_pair : verseCount .Greek v0_75 = 64 ∧ verseTotal .Greek v0_75 = 6200 := ⟨rfl, rfl⟩

/-- Matthew 4:12 (Pym 52, 5205). -/
def v0_76 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Alpha, .Nu, .Epsilon, .Chi, .Omega, .Rho, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .Nu]
  ]
theorem v0_76_pair : verseCount .Greek v0_76 = 52 ∧ verseTotal .Greek v0_76 = 5205 := ⟨rfl, rfl⟩

/-- Matthew 4:13 (Pym 91, 9130). -/
def v0_77 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Iota, .Pi, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Nu, .Alpha, .Zeta, .Alpha, .Rho, .Alpha],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Omega, .Kappa, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Phi, .Alpha, .Rho, .Nu, .Alpha, .Omicron, .Upsilon, .Mu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Omicron, .Rho, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Zeta, .Alpha, .Beta, .Omicron, .Upsilon, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Epsilon, .Phi, .Theta, .Alpha, .Lambda, .Iota, .Mu]
  ]
theorem v0_77_pair : verseCount .Greek v0_77 = 91 ∧ verseTotal .Greek v0_77 = 9130 := ⟨rfl, rfl⟩

/-- Matthew 4:14 (Pym 45, 5368). -/
def v0_78 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Rho, .Eta, .Theta, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Eta, .Sigma, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_78_pair : verseCount .Greek v0_78 = 45 ∧ verseTotal .Greek v0_78 = 5368 := ⟨rfl, rfl⟩

/-- Matthew 4:15 (Pym 67, 6762). -/
def v0_79 : VerseOf .Greek := [
    [.Gamma, .Eta],
    [.Zeta, .Alpha, .Beta, .Omicron, .Upsilon, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Eta],
    [.Nu, .Epsilon, .Phi, .Theta, .Alpha, .Lambda, .Iota, .Mu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Omicron, .Rho, .Delta, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu]
  ]
theorem v0_79_pair : verseCount .Greek v0_79 = 67 ∧ verseTotal .Greek v0_79 = 6762 := ⟨rfl, rfl⟩

/-- Matthew 4:16 (Pym 90, 9733). -/
def v0_80 : VerseOf .Greek := [
    [.Omicron],
    [.Lambda, .Alpha, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Sigma, .Kappa, .Omicron, .Tau, .Iota, .Alpha],
    [.Phi, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Omega, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Kappa, .Iota, .Alpha],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Phi, .Omega, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_80_pair : verseCount .Greek v0_80 = 90 ∧ verseTotal .Greek v0_80 = 9733 := ⟨rfl, rfl⟩

/-- Matthew 4:17 (Pym 77, 7327). -/
def v0_81 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Eta, .Gamma, .Gamma, .Iota, .Kappa, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu]
  ]
theorem v0_81_pair : verseCount .Greek v0_81 = 77 ∧ verseTotal .Greek v0_81 = 7327 := ⟨rfl, rfl⟩

/-- Matthew 4:18 (Pym 151, 13640). -/
def v0_82 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Delta, .Upsilon, .Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Mu, .Phi, .Iota, .Beta, .Lambda, .Eta, .Sigma, .Tau, .Rho, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Lambda, .Iota, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_82_pair : verseCount .Greek v0_82 = 151 ∧ verseTotal .Greek v0_82 = 13640 := ⟨rfl, rfl⟩

/-- Matthew 4:19 (Pym 54, 7435). -/
def v0_83 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Lambda, .Iota, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu]
  ]
theorem v0_83_pair : verseCount .Greek v0_83 = 54 ∧ verseTotal .Greek v0_83 = 7435 := ⟨rfl, rfl⟩

/-- Matthew 4:20 (Pym 40, 5972). -/
def v0_84 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Phi, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha],
    [.Delta, .Iota, .Kappa, .Tau, .Upsilon, .Alpha],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_84_pair : verseCount .Greek v0_84 = 40 ∧ verseTotal .Greek v0_84 = 5972 := ⟨rfl, rfl⟩

/-- Matthew 4:21 (Pym 164, 20707). -/
def v0_85 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Upsilon, .Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Zeta, .Epsilon, .Beta, .Epsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Lambda, .Omicron, .Iota, .Omega],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Zeta, .Epsilon, .Beta, .Epsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Tau, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Alpha],
    [.Delta, .Iota, .Kappa, .Tau, .Upsilon, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_85_pair : verseCount .Greek v0_85 = 164 ∧ verseTotal .Greek v0_85 = 20707 := ⟨rfl, rfl⟩

/-- Matthew 4:22 (Pym 57, 8105). -/
def v0_86 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Phi, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_86_pair : verseCount .Greek v0_86 = 57 ∧ verseTotal .Greek v0_86 = 8105 := ⟨rfl, rfl⟩

/-- Matthew 4:23 (Pym 135, 14201). -/
def v0_87 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Eta, .Gamma, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Omicron, .Lambda, .Eta],
    [.Tau, .Eta],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Nu, .Omicron, .Sigma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Mu, .Alpha, .Lambda, .Alpha, .Kappa, .Iota, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Lambda, .Alpha, .Omega]
  ]
theorem v0_87_pair : verseCount .Greek v0_87 = 135 ∧ verseTotal .Greek v0_87 = 14201 := ⟨rfl, rfl⟩

/-- Matthew 4:24 (Pym 182, 18767). -/
def v0_88 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Eta],
    [.Alpha, .Kappa, .Omicron, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Upsilon, .Rho, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Kappa, .Omega, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Kappa, .Iota, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Nu, .Omicron, .Sigma, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Sigma, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Epsilon, .Lambda, .Eta, .Nu, .Iota, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Upsilon, .Tau, .Iota, .Kappa, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_88_pair : verseCount .Greek v0_88 = 182 ∧ verseTotal .Greek v0_88 = 18767 := ⟨rfl, rfl⟩

/-- Matthew 4:25 (Pym 101, 9934). -/
def v0_89 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Kappa, .Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Omicron, .Rho, .Delta, .Alpha, .Nu, .Omicron, .Upsilon]
  ]
theorem v0_89_pair : verseCount .Greek v0_89 = 101 ∧ verseTotal .Greek v0_89 = 9934 := ⟨rfl, rfl⟩

/-- Matthew 5:1 (Pym 75, 10036). -/
def v0_90 : VerseOf .Greek := [
    [.Iota, .Delta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Lambda, .Theta, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_90_pair : verseCount .Greek v0_90 = 75 ∧ verseTotal .Greek v0_90 = 10036 := ⟨rfl, rfl⟩

/-- Matthew 5:2 (Pym 42, 5133). -/
def v0_91 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Omicron, .Iota, .Xi, .Alpha, .SigmaFinal],
    [.Tau, .Omicron],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu]
  ]
theorem v0_91_pair : verseCount .Greek v0_91 = 42 ∧ verseTotal .Greek v0_91 = 5133 := ⟨rfl, rfl⟩

/-- Matthew 5:3 (Pym 58, 9562). -/
def v0_92 : VerseOf .Greek := [
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Tau, .Omega, .Chi, .Omicron, .Iota],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu]
  ]
theorem v0_92_pair : verseCount .Greek v0_92 = 58 ∧ verseTotal .Greek v0_92 = 9562 := ⟨rfl, rfl⟩

/-- Matthew 5:4 (Pym 43, 3550). -/
def v0_93 : VerseOf .Greek := [
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Epsilon, .Nu, .Theta, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_93_pair : verseCount .Greek v0_93 = 43 ∧ verseTotal .Greek v0_93 = 3550 := ⟨rfl, rfl⟩

/-- Matthew 5:5 (Pym 44, 3584). -/
def v0_94 : VerseOf .Greek := [
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Alpha, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu]
  ]
theorem v0_94_pair : verseCount .Greek v0_94 = 44 ∧ verseTotal .Greek v0_94 = 3584 := ⟨rfl, rfl⟩

/-- Matthew 5:6 (Pym 66, 8193). -/
def v0_95 : VerseOf .Greek := [
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Epsilon, .Iota, .Nu, .Omega, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Psi, .Omega, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Chi, .Omicron, .Rho, .Tau, .Alpha, .Sigma, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_95_pair : verseCount .Greek v0_95 = 66 ∧ verseTotal .Greek v0_95 = 8193 := ⟨rfl, rfl⟩

/-- Matthew 5:7 (Pym 39, 2602). -/
def v0_96 : VerseOf .Greek := [
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Mu, .Omicron, .Nu, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_96_pair : verseCount .Greek v0_96 = 39 ∧ verseTotal .Greek v0_96 = 2602 := ⟨rfl, rfl⟩

/-- Matthew 5:8 (Pym 47, 3903). -/
def v0_97 : VerseOf .Greek := [
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Omicron, .Iota],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Omicron, .Psi, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_97_pair : verseCount .Greek v0_97 = 47 ∧ verseTotal .Greek v0_97 = 3903 := ⟨rfl, rfl⟩

/-- Matthew 5:9 (Pym 48, 3656). -/
def v0_98 : VerseOf .Greek := [
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Omicron, .Pi, .Omicron, .Iota, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_98_pair : verseCount .Greek v0_98 = 48 ∧ verseTotal .Greek v0_98 = 3656 := ⟨rfl, rfl⟩

/-- Matthew 5:10 (Pym 70, 7825). -/
def v0_99 : VerseOf .Greek := [
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Delta, .Epsilon, .Delta, .Iota, .Omega, .Gamma, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Epsilon, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu]
  ]
theorem v0_99_pair : verseCount .Greek v0_99 = 70 ∧ verseTotal .Greek v0_99 = 7825 := ⟨rfl, rfl⟩

/-- Matthew 5:11 (Pym 89, 10267). -/
def v0_100 : VerseOf .Greek := [
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Omicron, .Nu, .Epsilon, .Iota, .Delta, .Iota, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Omega, .Xi, .Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Omega, .Sigma, .Iota, .Nu],
    [.Pi, .Alpha, .Nu],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_100_pair : verseCount .Greek v0_100 = 89 ∧ verseTotal .Greek v0_100 = 10267 := ⟨rfl, rfl⟩

/-- Matthew 5:12 (Pym 91, 13470). -/
def v0_101 : VerseOf .Greek := [
    [.Chi, .Alpha, .Iota, .Rho, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Alpha, .Lambda, .Lambda, .Iota, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Mu, .Iota, .Sigma, .Theta, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Omicron, .Lambda, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Delta, .Iota, .Omega, .Xi, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_101_pair : verseCount .Greek v0_101 = 91 ∧ verseTotal .Greek v0_101 = 13470 := ⟨rfl, rfl⟩

/-- Matthew 5:13 (Pym 113, 13204). -/
def v0_102 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Alpha, .Lambda, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron],
    [.Alpha, .Lambda, .Alpha, .SigmaFinal],
    [.Mu, .Omega, .Rho, .Alpha, .Nu, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Iota, .Nu, .Iota],
    [.Alpha, .Lambda, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Iota, .Sigma, .Chi, .Upsilon, .Epsilon, .Iota],
    [.Epsilon, .Tau, .Iota],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Beta, .Lambda, .Eta, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Xi, .Omega],
    [.Kappa, .Alpha, .Tau, .Alpha, .Pi, .Alpha, .Tau, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu]
  ]
theorem v0_102_pair : verseCount .Greek v0_102 = 113 ∧ verseTotal .Greek v0_102 = 13204 := ⟨rfl, rfl⟩

/-- Matthew 5:14 (Pym 62, 8736). -/
def v0_103 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Phi, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Iota, .SigmaFinal],
    [.Kappa, .Rho, .Upsilon, .Beta, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Pi, .Alpha, .Nu, .Omega],
    [.Omicron, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Eta]
  ]
theorem v0_103_pair : verseCount .Greek v0_103 = 62 ∧ verseTotal .Greek v0_103 = 8736 := ⟨rfl, rfl⟩

/-- Matthew 5:15 (Pym 89, 8338). -/
def v0_104 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Lambda, .Upsilon, .Chi, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Theta, .Epsilon, .Alpha, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Omicron, .Delta, .Iota, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Lambda, .Upsilon, .Chi, .Nu, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Mu, .Pi, .Epsilon, .Iota],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha]
  ]
theorem v0_104_pair : verseCount .Greek v0_104 = 89 ∧ verseTotal .Greek v0_104 = 8338 := ⟨rfl, rfl⟩

/-- Matthew 5:16 (Pym 107, 19956). -/
def v0_105 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Lambda, .Alpha, .Mu, .Psi, .Alpha, .Tau, .Omega],
    [.Tau, .Omicron],
    [.Phi, .Omega, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Iota, .Delta, .Omega, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Kappa, .Alpha, .Lambda, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Xi, .Alpha, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_105_pair : verseCount .Greek v0_105 = 107 ∧ verseTotal .Greek v0_105 = 19956 := ⟨rfl, rfl⟩

/-- Matthew 5:17 (Pym 77, 8089). -/
def v0_106 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Nu, .Omicron, .Mu, .Iota, .Sigma, .Eta, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Eta],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Sigma, .Alpha, .Iota]
  ]
theorem v0_106_pair : verseCount .Greek v0_106 = 77 ∧ verseTotal .Greek v0_106 = 8089 := ⟨rfl, rfl⟩

/-- Matthew 5:18 (Pym 96, 9370). -/
def v0_107 : VerseOf .Greek := [
    [.Alpha, .Mu, .Eta, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Theta, .Eta],
    [.Omicron],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Gamma, .Eta],
    [.Iota, .Omega, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Eta],
    [.Mu, .Iota, .Alpha],
    [.Kappa, .Epsilon, .Rho, .Alpha, .Iota, .Alpha],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Theta, .Eta],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v0_107_pair : verseCount .Greek v0_107 = 96 ∧ verseTotal .Greek v0_107 = 9370 := ⟨rfl, rfl⟩

/-- Matthew 5:19 (Pym 174, 24866). -/
def v0_108 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Lambda, .Upsilon, .Sigma, .Eta],
    [.Mu, .Iota, .Alpha, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Chi, .Iota, .Sigma, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Delta, .Alpha, .Xi, .Eta],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Chi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu],
    [.Omicron, .SigmaFinal],
    [.Delta],
    [.Alpha, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Delta, .Alpha, .Xi, .Eta],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .SigmaFinal],
    [.Kappa, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu]
  ]
theorem v0_108_pair : verseCount .Greek v0_108 = 174 ∧ verseTotal .Greek v0_108 = 24866 := ⟨rfl, rfl⟩

/-- Matthew 5:20 (Pym 113, 14236). -/
def v0_109 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Sigma, .Eta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Eta],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omega, .Nu],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu]
  ]
theorem v0_109_pair : verseCount .Greek v0_109 = 113 ∧ verseTotal .Greek v0_109 = 14236 := ⟨rfl, rfl⟩

/-- Matthew 5:21 (Pym 71, 8815). -/
def v0_110 : VerseOf .Greek := [
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Rho, .Rho, .Epsilon, .Theta, .Eta],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Phi, .Omicron, .Nu, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .SigmaFinal],
    [.Delta],
    [.Alpha, .Nu],
    [.Phi, .Omicron, .Nu, .Epsilon, .Upsilon, .Sigma, .Eta],
    [.Epsilon, .Nu, .Omicron, .Chi, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Iota]
  ]
theorem v0_110_pair : verseCount .Greek v0_110 = 71 ∧ verseTotal .Greek v0_110 = 8815 := ⟨rfl, rfl⟩

/-- Matthew 5:22 (Pym 155, 22868). -/
def v0_111 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Omicron, .Rho, .Gamma, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Omicron, .Chi, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Iota],
    [.Omicron, .SigmaFinal],
    [.Delta],
    [.Alpha, .Nu],
    [.Epsilon, .Iota, .Pi, .Eta],
    [.Tau, .Omega],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Rho, .Alpha, .Kappa, .Alpha],
    [.Epsilon, .Nu, .Omicron, .Chi, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Delta, .Rho, .Iota, .Omega],
    [.Omicron, .SigmaFinal],
    [.Delta],
    [.Alpha, .Nu],
    [.Epsilon, .Iota, .Pi, .Eta],
    [.Mu, .Omega, .Rho, .Epsilon],
    [.Epsilon, .Nu, .Omicron, .Chi, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Epsilon, .Epsilon, .Nu, .Nu, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Upsilon, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v0_111_pair : verseCount .Greek v0_111 = 155 ∧ verseTotal .Greek v0_111 = 22868 := ⟨rfl, rfl⟩

/-- Matthew 5:23 (Pym 81, 10149). -/
def v0_112 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Phi, .Epsilon, .Rho, .Eta, .SigmaFinal],
    [.Tau, .Omicron],
    [.Delta, .Omega, .Rho, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota],
    [.Mu, .Nu, .Eta, .Sigma, .Theta, .Eta, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Tau, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_112_pair : verseCount .Greek v0_112 = 81 ∧ verseTotal .Greek v0_112 = 10149 := ⟨rfl, rfl⟩

/-- Matthew 5:24 (Pym 107, 15707). -/
def v0_113 : VerseOf .Greek := [
    [.Alpha, .Phi, .Epsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Delta, .Omega, .Rho, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha, .Lambda, .Lambda, .Alpha, .Gamma, .Eta, .Theta, .Iota],
    [.Tau, .Omega],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Phi, .Epsilon, .Rho, .Epsilon],
    [.Tau, .Omicron],
    [.Delta, .Omega, .Rho, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_113_pair : verseCount .Greek v0_113 = 107 ∧ verseTotal .Greek v0_113 = 15707 := ⟨rfl, rfl⟩

/-- Matthew 5:25 (Pym 121, 18710). -/
def v0_114 : VerseOf .Greek := [
    [.Iota, .Sigma, .Theta, .Iota],
    [.Epsilon, .Upsilon, .Nu, .Omicron, .Omega, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Nu, .Tau, .Iota, .Delta, .Iota, .Kappa, .Omega],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Alpha, .Chi, .Upsilon],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Delta, .Omega],
    [.Mu, .Eta, .Pi, .Omicron, .Tau, .Epsilon],
    [.Sigma, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omega],
    [.Omicron],
    [.Alpha, .Nu, .Tau, .Iota, .Delta, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Kappa, .Rho, .Iota, .Tau, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Rho, .Iota, .Tau, .Eta, .SigmaFinal],
    [.Tau, .Omega],
    [.Upsilon, .Pi, .Eta, .Rho, .Epsilon, .Tau, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta, .Nu],
    [.Beta, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Eta]
  ]
theorem v0_114_pair : verseCount .Greek v0_114 = 121 ∧ verseTotal .Greek v0_114 = 18710 := ⟨rfl, rfl⟩

/-- Matthew 5:26 (Pym 59, 6616). -/
def v0_115 : VerseOf .Greek := [
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Nu],
    [.Alpha, .Pi, .Omicron, .Delta, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Delta, .Rho, .Alpha, .Nu, .Tau, .Eta, .Nu]
  ]
theorem v0_115_pair : verseCount .Greek v0_115 = 59 ∧ verseTotal .Greek v0_115 = 6616 := ⟨rfl, rfl⟩

/-- Matthew 5:27 (Pym 29, 3621). -/
def v0_116 : VerseOf .Greek := [
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Rho, .Rho, .Epsilon, .Theta, .Eta],
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Iota, .Chi, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_116_pair : verseCount .Greek v0_116 = 29 ∧ verseTotal .Greek v0_116 = 3621 := ⟨rfl, rfl⟩

/-- Matthew 5:28 (Pym 87, 10514). -/
def v0_117 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omega, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Eta, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Eta, .Delta, .Eta],
    [.Epsilon, .Mu, .Omicron, .Iota, .Chi, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_117_pair : verseCount .Greek v0_117 = 87 ∧ verseTotal .Greek v0_117 = 10514 := ⟨rfl, rfl⟩

/-- Matthew 5:29 (Pym 130, 12283). -/
def v0_118 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron],
    [.Delta, .Epsilon, .Xi, .Iota, .Omicron, .SigmaFinal],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Zeta, .Epsilon, .Iota],
    [.Sigma, .Epsilon],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Lambda, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Sigma, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Mu, .Phi, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Sigma, .Omicron, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Pi, .Omicron, .Lambda, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega, .Nu],
    [.Mu, .Epsilon, .Lambda, .Omega, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Beta, .Lambda, .Eta, .Theta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Epsilon, .Epsilon, .Nu, .Nu, .Alpha, .Nu]
  ]
theorem v0_118_pair : verseCount .Greek v0_118 = 130 ∧ verseTotal .Greek v0_118 = 12283 := ⟨rfl, rfl⟩

/-- Matthew 5:30 (Pym 128, 12543). -/
def v0_119 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Eta],
    [.Delta, .Epsilon, .Xi, .Iota, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Chi, .Epsilon, .Iota, .Rho],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Zeta, .Epsilon, .Iota],
    [.Sigma, .Epsilon],
    [.Epsilon, .Kappa, .Kappa, .Omicron, .Psi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Lambda, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Sigma, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Mu, .Phi, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Sigma, .Omicron, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Pi, .Omicron, .Lambda, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega, .Nu],
    [.Mu, .Epsilon, .Lambda, .Omega, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Epsilon, .Epsilon, .Nu, .Nu, .Alpha, .Nu],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Eta]
  ]
theorem v0_119_pair : verseCount .Greek v0_119 = 128 ∧ verseTotal .Greek v0_119 = 12543 := ⟨rfl, rfl⟩

/-- Matthew 5:31 (Pym 52, 6225). -/
def v0_120 : VerseOf .Greek := [
    [.Epsilon, .Rho, .Rho, .Epsilon, .Theta, .Eta],
    [.Delta, .Epsilon],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Eta],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Omicron, .Tau, .Omega],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .Omicron, .Nu]
  ]
theorem v0_120_pair : verseCount .Greek v0_120 = 52 ∧ verseTotal .Greek v0_120 = 6225 := ⟨rfl, rfl⟩

/-- Matthew 5:32 (Pym 118, 12751). -/
def v0_121 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Rho, .Nu, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Mu, .Omicron, .Iota, .Chi, .Epsilon, .Upsilon, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Lambda, .Upsilon, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Gamma, .Alpha, .Mu, .Eta, .Sigma, .Eta],
    [.Mu, .Omicron, .Iota, .Chi, .Alpha, .Tau, .Alpha, .Iota]
  ]
theorem v0_121_pair : verseCount .Greek v0_121 = 118 ∧ verseTotal .Greek v0_121 = 12751 := ⟨rfl, rfl⟩

/-- Matthew 5:33 (Pym 79, 10861). -/
def v0_122 : VerseOf .Greek := [
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Rho, .Rho, .Epsilon, .Theta, .Eta],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Iota, .Omicron, .Rho, .Kappa, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Delta, .Omega, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Rho, .Kappa, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_122_pair : verseCount .Greek v0_122 = 79 ∧ verseTotal .Greek v0_122 = 10861 := ⟨rfl, rfl⟩

/-- Matthew 5:34 (Pym 60, 9321). -/
def v0_123 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Mu, .Eta],
    [.Omicron, .Mu, .Omicron, .Sigma, .Alpha, .Iota],
    [.Omicron, .Lambda, .Omega, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_123_pair : verseCount .Greek v0_123 = 60 ∧ verseTotal .Greek v0_123 = 9321 := ⟨rfl, rfl⟩

/-- Matthew 5:35 (Pym 88, 11227). -/
def v0_124 : VerseOf .Greek := [
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Gamma, .Eta],
    [.Omicron, .Tau, .Iota],
    [.Upsilon, .Pi, .Omicron, .Pi, .Omicron, .Delta, .Iota, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Delta, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Omicron, .Lambda, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_124_pair : verseCount .Greek v0_124 = 88 ∧ verseTotal .Greek v0_124 = 11227 := ⟨rfl, rfl⟩

/-- Matthew 5:36 (Pym 66, 6253). -/
def v0_125 : VerseOf .Greek := [
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .Mu, .Omicron, .Sigma, .Eta, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Alpha, .Iota],
    [.Mu, .Iota, .Alpha, .Nu],
    [.Tau, .Rho, .Iota, .Chi, .Alpha],
    [.Lambda, .Epsilon, .Upsilon, .Kappa, .Eta, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Eta],
    [.Mu, .Epsilon, .Lambda, .Alpha, .Iota, .Nu, .Alpha, .Nu]
  ]
theorem v0_125_pair : verseCount .Greek v0_125 = 66 ∧ verseTotal .Greek v0_125 = 6253 := ⟨rfl, rfl⟩

/-- Matthew 5:37 (Pym 61, 9261). -/
def v0_126 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Tau, .Omega],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Nu, .Alpha, .Iota],
    [.Nu, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_126_pair : verseCount .Greek v0_126 = 61 ∧ verseTotal .Greek v0_126 = 9261 := ⟨rfl, rfl⟩

/-- Matthew 5:38 (Pym 57, 5513). -/
def v0_127 : VerseOf .Greek := [
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Rho, .Rho, .Epsilon, .Theta, .Eta],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Nu],
    [.Alpha, .Nu, .Tau, .Iota],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Delta, .Omicron, .Nu, .Tau, .Alpha],
    [.Alpha, .Nu, .Tau, .Iota],
    [.Omicron, .Delta, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_127_pair : verseCount .Greek v0_127 = 57 ∧ verseTotal .Greek v0_127 = 5513 := ⟨rfl, rfl⟩

/-- Matthew 5:39 (Pym 91, 11072). -/
def v0_128 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Mu, .Eta],
    [.Alpha, .Nu, .Tau, .Iota, .Sigma, .Tau, .Eta, .Nu, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omega],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Sigma, .Epsilon],
    [.Rho, .Alpha, .Pi, .Iota, .Zeta, .Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Delta, .Epsilon, .Xi, .Iota, .Alpha, .Nu],
    [.Sigma, .Iota, .Alpha, .Gamma, .Omicron, .Nu, .Alpha],
    [.Sigma, .Tau, .Rho, .Epsilon, .Psi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta, .Nu]
  ]
theorem v0_128_pair : verseCount .Greek v0_128 = 91 ∧ verseTotal .Greek v0_128 = 11072 := ⟨rfl, rfl⟩

/-- Matthew 5:40 (Pym 64, 8162). -/
def v0_129 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Lambda, .Omicron, .Nu, .Tau, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Kappa, .Rho, .Iota, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Iota, .Tau, .Omega, .Nu, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Phi, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Omicron, .Nu]
  ]
theorem v0_129_pair : verseCount .Greek v0_129 = 64 ∧ verseTotal .Greek v0_129 = 8162 := ⟨rfl, rfl⟩

/-- Matthew 5:41 (Pym 44, 4488). -/
def v0_130 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Sigma, .Epsilon],
    [.Alpha, .Gamma, .Gamma, .Alpha, .Rho, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Iota],
    [.Mu, .Iota, .Lambda, .Iota, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Upsilon, .Omicron]
  ]
theorem v0_130_pair : verseCount .Greek v0_130 = 44 ∧ verseTotal .Greek v0_130 = 4488 := ⟨rfl, rfl⟩

/-- Matthew 5:42 (Pym 56, 6451). -/
def v0_131 : VerseOf .Greek := [
    [.Tau, .Omega],
    [.Alpha, .Iota, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Iota],
    [.Sigma, .Epsilon],
    [.Delta, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Lambda, .Omicron, .Nu, .Tau, .Alpha],
    [.Alpha, .Pi, .Omicron],
    [.Sigma, .Omicron, .Upsilon],
    [.Delta, .Alpha, .Nu, .Iota, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Rho, .Alpha, .Phi, .Eta, .SigmaFinal]
  ]
theorem v0_131_pair : verseCount .Greek v0_131 = 56 ∧ verseTotal .Greek v0_131 = 6451 := ⟨rfl, rfl⟩

/-- Matthew 5:43 (Pym 62, 6285). -/
def v0_132 : VerseOf .Greek := [
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Rho, .Rho, .Epsilon, .Theta, .Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Lambda, .Eta, .Sigma, .Iota, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Iota, .Sigma, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Chi, .Theta, .Rho, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_132_pair : verseCount .Greek v0_132 = 62 ∧ verseTotal .Greek v0_132 = 6285 := ⟨rfl, rfl⟩

/-- Matthew 5:44 (Pym 69, 12375). -/
def v0_133 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Theta, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Omega, .Nu],
    [.Delta, .Iota, .Omega, .Kappa, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_133_pair : verseCount .Greek v0_133 = 69 ∧ verseTotal .Greek v0_133 = 12375 := ⟨rfl, rfl⟩

/-- Matthew 5:45 (Pym 117, 13115). -/
def v0_134 : VerseOf .Greek := [
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Eta, .Sigma, .Theta, .Epsilon],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Eta, .Lambda, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Alpha, .Tau, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Rho, .Epsilon, .Chi, .Epsilon, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Delta, .Iota, .Kappa, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_134_pair : verseCount .Greek v0_134 = 117 ∧ verseTotal .Greek v0_134 = 13115 := ⟨rfl, rfl⟩

/-- Matthew 5:46 (Pym 77, 9886). -/
def v0_135 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Eta, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Mu, .Iota, .Sigma, .Theta, .Omicron, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Tau, .Epsilon, .Lambda, .Omega, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_135_pair : verseCount .Greek v0_135 = 77 ∧ verseTotal .Greek v0_135 = 9886 := ⟨rfl, rfl⟩

/-- Matthew 5:47 (Pym 83, 9442). -/
def v0_136 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Eta, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Tau, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Theta, .Nu, .Iota, .Kappa, .Omicron, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_136_pair : verseCount .Greek v0_136 = 83 ∧ verseTotal .Greek v0_136 = 9442 := ⟨rfl, rfl⟩

/-- Matthew 5:48 (Pym 54, 7034). -/
def v0_137 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omicron, .Iota],
    [.Omega, .SigmaFinal],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_137_pair : verseCount .Greek v0_137 = 54 ∧ verseTotal .Greek v0_137 = 7034 := ⟨rfl, rfl⟩

/-- Matthew 6:1 (Pym 130, 17174). -/
def v0_138 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Mu, .Eta],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Alpha, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Gamma, .Epsilon],
    [.Mu, .Iota, .Sigma, .Theta, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Tau, .Rho, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_138_pair : verseCount .Greek v0_138 = 130 ∧ verseTotal .Greek v0_138 = 17174 := ⟨rfl, rfl⟩

/-- Matthew 6:2 (Pym 163, 22256). -/
def v0_139 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Mu, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Mu, .Eta],
    [.Sigma, .Alpha, .Lambda, .Pi, .Iota, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Omicron, .Iota],
    [.Upsilon, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Tau, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Rho, .Upsilon, .Mu, .Alpha, .Iota, .SigmaFinal],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Alpha, .Sigma, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Pi, .Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Iota, .Sigma, .Theta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_139_pair : verseCount .Greek v0_139 = 163 ∧ verseTotal .Greek v0_139 = 22256 := ⟨rfl, rfl⟩

/-- Matthew 6:3 (Pym 60, 7434). -/
def v0_140 : VerseOf .Greek := [
    [.Sigma, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Mu, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Mu, .Eta],
    [.Gamma, .Nu, .Omega, .Tau, .Omega],
    [.Eta],
    [.Alpha, .Rho, .Iota, .Sigma, .Tau, .Epsilon, .Rho, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Eta],
    [.Delta, .Epsilon, .Xi, .Iota, .Alpha],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_140_pair : verseCount .Greek v0_140 = 60 ∧ verseTotal .Greek v0_140 = 7434 := ⟨rfl, rfl⟩

/-- Matthew 6:4 (Pym 69, 12109). -/
def v0_141 : VerseOf .Greek := [
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Eta],
    [.Sigma, .Omicron, .Upsilon],
    [.Eta],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Mu, .Omicron, .Sigma, .Upsilon, .Nu, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Rho, .Upsilon, .Pi, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Rho, .Upsilon, .Pi, .Tau, .Omega],
    [.Alpha, .Pi, .Omicron, .Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Sigma, .Omicron, .Iota]
  ]
theorem v0_141_pair : verseCount .Greek v0_141 = 69 ∧ verseTotal .Greek v0_141 = 12109 := ⟨rfl, rfl⟩

/-- Matthew 6:5 (Pym 171, 26399). -/
def v0_142 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Eta, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Omega, .SigmaFinal],
    [.Omicron, .Iota],
    [.Upsilon, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Tau, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Phi, .Iota, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Gamma, .Omega, .Nu, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Pi, .Lambda, .Alpha, .Tau, .Epsilon, .Iota, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Omega, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Phi, .Alpha, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Pi, .Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Iota, .Sigma, .Theta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_142_pair : verseCount .Greek v0_142 = 171 ∧ verseTotal .Greek v0_142 = 26399 := ⟨rfl, rfl⟩

/-- Matthew 6:6 (Pym 130, 20317). -/
def v0_143 : VerseOf .Greek := [
    [.Sigma, .Upsilon],
    [.Delta, .Epsilon],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Eta],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Tau, .Alpha, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Lambda, .Epsilon, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Theta, .Upsilon, .Rho, .Alpha, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Xi, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Tau, .Rho, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Rho, .Upsilon, .Pi, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Rho, .Upsilon, .Pi, .Tau, .Omega],
    [.Alpha, .Pi, .Omicron, .Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Sigma, .Omicron, .Iota]
  ]
theorem v0_143_pair : verseCount .Greek v0_143 = 130 ∧ verseTotal .Greek v0_143 = 20317 := ⟨rfl, rfl⟩

/-- Matthew 6:7 (Pym 92, 9894). -/
def v0_144 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Beta, .Alpha, .Tau, .Tau, .Alpha, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Eta, .Tau, .Epsilon],
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Omicron, .Iota],
    [.Epsilon, .Theta, .Nu, .Iota, .Kappa, .Omicron, .Iota],
    [.Delta, .Omicron, .Kappa, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Omicron, .Lambda, .Upsilon, .Lambda, .Omicron, .Gamma, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Sigma, .Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_144_pair : verseCount .Greek v0_144 = 92 ∧ verseTotal .Greek v0_144 = 9894 := ⟨rfl, rfl⟩

/-- Matthew 6:8 (Pym 73, 10496). -/
def v0_145 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .Theta, .Eta, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Delta, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omega, .Nu],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Iota, .Tau, .Eta, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_145_pair : verseCount .Greek v0_145 = 73 ∧ verseTotal .Greek v0_145 = 10496 := ⟨rfl, rfl⟩

/-- Matthew 6:9 (Pym 67, 10212). -/
def v0_146 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho],
    [.Eta, .Mu, .Omega, .Nu],
    [.Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Alpha, .Sigma, .Theta, .Eta, .Tau, .Omega],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_146_pair : verseCount .Greek v0_146 = 67 ∧ verseTotal .Greek v0_146 = 10212 := ⟨rfl, rfl⟩

/-- Matthew 6:10 (Pym 56, 7215). -/
def v0_147 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Tau, .Omega],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta, .Tau, .Omega],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_147_pair : verseCount .Greek v0_147 = 56 ∧ verseTotal .Greek v0_147 = 7215 := ⟨rfl, rfl⟩

/-- Matthew 6:11 (Pym 38, 4009). -/
def v0_148 : VerseOf .Greek := [
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .Nu],
    [.Delta, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Iota, .Nu],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu]
  ]
theorem v0_148_pair : verseCount .Greek v0_148 = 38 ∧ verseTotal .Greek v0_148 = 4009 := ⟨rfl, rfl⟩

/-- Matthew 6:12 (Pym 63, 7537). -/
def v0_149 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Epsilon, .SigmaFinal],
    [.Eta, .Mu, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Eta, .Mu, .Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Phi, .Eta, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_149_pair : verseCount .Greek v0_149 = 63 ∧ verseTotal .Greek v0_149 = 7537 := ⟨rfl, rfl⟩

/-- Matthew 6:13 (Pym 57, 4326). -/
def v0_150 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Nu, .Epsilon, .Gamma, .Kappa, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Mu, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Rho, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Upsilon]
  ]
theorem v0_150_pair : verseCount .Greek v0_150 = 57 ∧ verseTotal .Greek v0_150 = 4326 := ⟨rfl, rfl⟩

/-- Matthew 6:14 (Pym 74, 10505). -/
def v0_151 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Phi, .Eta, .Tau, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Pi, .Tau, .Omega, .Mu, .Alpha, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Phi, .Eta, .Sigma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Iota, .Omicron, .SigmaFinal]
  ]
theorem v0_151_pair : verseCount .Greek v0_151 = 74 ∧ verseTotal .Greek v0_151 = 10505 := ⟨rfl, rfl⟩

/-- Matthew 6:15 (Pym 62, 9174). -/
def v0_152 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Alpha, .Phi, .Eta, .Tau, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Phi, .Eta, .Sigma, .Epsilon, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Pi, .Tau, .Omega, .Mu, .Alpha, .Tau, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_152_pair : verseCount .Greek v0_152 = 62 ∧ verseTotal .Greek v0_152 = 9174 := ⟨rfl, rfl⟩

/-- Matthew 6:16 (Pym 144, 21834). -/
def v0_153 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Nu, .Eta, .Sigma, .Tau, .Epsilon, .Upsilon, .Eta, .Tau, .Epsilon],
    [.Mu, .Eta],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Omega, .SigmaFinal],
    [.Omicron, .Iota],
    [.Upsilon, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Tau, .Alpha, .Iota],
    [.Sigma, .Kappa, .Upsilon, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota],
    [.Alpha, .Phi, .Alpha, .Nu, .Iota, .Zeta, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Phi, .Alpha, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Nu, .Eta, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Pi, .Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Iota, .Sigma, .Theta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_153_pair : verseCount .Greek v0_153 = 144 ∧ verseTotal .Greek v0_153 = 21834 := ⟨rfl, rfl⟩

/-- Matthew 6:17 (Pym 53, 8113). -/
def v0_154 : VerseOf .Greek := [
    [.Sigma, .Upsilon],
    [.Delta, .Epsilon],
    [.Nu, .Eta, .Sigma, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Alpha, .Lambda, .Epsilon, .Iota, .Psi, .Alpha, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Nu, .Iota, .Psi, .Alpha, .Iota]
  ]
theorem v0_154_pair : verseCount .Greek v0_154 = 53 ∧ verseTotal .Greek v0_154 = 8113 := ⟨rfl, rfl⟩

/-- Matthew 6:18 (Pym 100, 18812). -/
def v0_155 : VerseOf .Greek := [
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Mu, .Eta],
    [.Phi, .Alpha, .Nu, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Nu, .Eta, .Sigma, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Tau, .Rho, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Rho, .Upsilon, .Phi, .Alpha, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Rho, .Upsilon, .Phi, .Alpha, .Iota, .Omega],
    [.Alpha, .Pi, .Omicron, .Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Sigma, .Omicron, .Iota]
  ]
theorem v0_155_pair : verseCount .Greek v0_155 = 100 ∧ verseTotal .Greek v0_155 = 18812 := ⟨rfl, rfl⟩

/-- Matthew 6:19 (Pym 98, 10757). -/
def v0_156 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Theta, .Eta, .Sigma, .Alpha, .Upsilon, .Rho, .Iota, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Theta, .Eta, .Sigma, .Alpha, .Upsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Sigma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Rho, .Omega, .Sigma, .Iota, .SigmaFinal],
    [.Alpha, .Phi, .Alpha, .Nu, .Iota, .Zeta, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Kappa, .Lambda, .Epsilon, .Pi, .Tau, .Alpha, .Iota],
    [.Delta, .Iota, .Omicron, .Rho, .Upsilon, .Sigma, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Lambda, .Epsilon, .Pi, .Tau, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_156_pair : verseCount .Greek v0_156 = 98 ∧ verseTotal .Greek v0_156 = 10757 := ⟨rfl, rfl⟩

/-- Matthew 6:20 (Pym 105, 13817). -/
def v0_157 : VerseOf .Greek := [
    [.Theta, .Eta, .Sigma, .Alpha, .Upsilon, .Rho, .Iota, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Theta, .Eta, .Sigma, .Alpha, .Upsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Sigma, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Beta, .Rho, .Omega, .Sigma, .Iota, .SigmaFinal],
    [.Alpha, .Phi, .Alpha, .Nu, .Iota, .Zeta, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Kappa, .Lambda, .Epsilon, .Pi, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Delta, .Iota, .Omicron, .Rho, .Upsilon, .Sigma, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Kappa, .Lambda, .Epsilon, .Pi, .Tau, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_157_pair : verseCount .Greek v0_157 = 105 ∧ verseTotal .Greek v0_157 = 13817 := ⟨rfl, rfl⟩

/-- Matthew 6:21 (Pym 46, 4418). -/
def v0_158 : VerseOf .Greek := [
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Theta, .Eta, .Sigma, .Alpha, .Upsilon, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_158_pair : verseCount .Greek v0_158 = 46 ∧ verseTotal .Greek v0_158 = 4418 := ⟨rfl, rfl⟩

/-- Matthew 6:22 (Pym 82, 12983). -/
def v0_159 : VerseOf .Greek := [
    [.Omicron],
    [.Lambda, .Upsilon, .Chi, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Eta],
    [.Omicron],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Phi, .Omega, .Tau, .Epsilon, .Iota, .Nu, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota]
  ]
theorem v0_159_pair : verseCount .Greek v0_159 = 82 ∧ verseTotal .Greek v0_159 = 12983 := ⟨rfl, rfl⟩

/-- Matthew 6:23 (Pym 93, 12138). -/
def v0_160 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .SigmaFinal],
    [.Eta],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Sigma, .Kappa, .Omicron, .Tau, .Epsilon, .Iota, .Nu, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron],
    [.Phi, .Omega, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Sigma, .Kappa, .Omicron, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Kappa, .Omicron, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Sigma, .Omicron, .Nu]
  ]
theorem v0_160_pair : verseCount .Greek v0_160 = 93 ∧ verseTotal .Greek v0_160 = 12138 := ⟨rfl, rfl⟩

/-- Matthew 6:24 (Pym 138, 13813). -/
def v0_161 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Delta, .Upsilon, .Sigma, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Eta],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Nu, .Alpha],
    [.Mu, .Iota, .Sigma, .Eta, .Sigma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Epsilon, .Iota],
    [.Eta],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Epsilon, .Xi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Phi, .Rho, .Omicron, .Nu, .Eta, .Sigma, .Epsilon, .Iota],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Theta, .Epsilon, .Omega],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Mu, .Omega, .Nu, .Alpha]
  ]
theorem v0_161_pair : verseCount .Greek v0_161 = 138 ∧ verseTotal .Greek v0_161 = 13813 := ⟨rfl, rfl⟩

/-- Matthew 6:25 (Pym 121, 21038). -/
def v0_162 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Mu, .Eta],
    [.Mu, .Epsilon, .Rho, .Iota, .Mu, .Nu, .Alpha, .Tau, .Epsilon],
    [.Tau, .Eta],
    [.Psi, .Upsilon, .Chi, .Eta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Iota],
    [.Phi, .Alpha, .Gamma, .Eta, .Tau, .Epsilon],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Tau, .Omega],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Iota],
    [.Epsilon, .Nu, .Delta, .Upsilon, .Sigma, .Eta, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Eta],
    [.Psi, .Upsilon, .Chi, .Eta],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Tau, .Rho, .Omicron, .Phi, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Delta, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_162_pair : verseCount .Greek v0_162 = 121 ∧ verseTotal .Greek v0_162 = 21038 := ⟨rfl, rfl⟩

/-- Matthew 6:26 (Pym 145, 18598). -/
def v0_163 : VerseOf .Greek := [
    [.Epsilon, .Mu, .Beta, .Lambda, .Epsilon, .Psi, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Tau, .Epsilon, .Iota, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Theta, .Epsilon, .Rho, .Iota, .Zeta, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Theta, .Eta, .Kappa, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Rho, .Epsilon, .Phi, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Omicron, .Upsilon, .Chi],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha, .Phi, .Epsilon, .Rho, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_163_pair : verseCount .Greek v0_163 = 145 ∧ verseTotal .Greek v0_163 = 18598 := ⟨rfl, rfl⟩

/-- Matthew 6:27 (Pym 62, 7217). -/
def v0_164 : VerseOf .Greek := [
    [.Tau, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Mu, .Epsilon, .Rho, .Iota, .Mu, .Nu, .Omega, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Eta, .Lambda, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Eta, .Chi, .Upsilon, .Nu],
    [.Epsilon, .Nu, .Alpha]
  ]
theorem v0_164_pair : verseCount .Greek v0_164 = 62 ∧ verseTotal .Greek v0_164 = 7217 := ⟨rfl, rfl⟩

/-- Matthew 6:28 (Pym 87, 9973). -/
def v0_165 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Epsilon, .Nu, .Delta, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Iota],
    [.Mu, .Epsilon, .Rho, .Iota, .Mu, .Nu, .Alpha, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Mu, .Alpha, .Theta, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Alpha],
    [.Kappa, .Rho, .Iota, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Rho, .Omicron, .Upsilon],
    [.Pi, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Xi, .Alpha, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Kappa, .Omicron, .Pi, .Iota, .Omega, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Nu, .Eta, .Theta, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_165_pair : verseCount .Greek v0_165 = 87 ∧ verseTotal .Greek v0_165 = 9973 := ⟨rfl, rfl⟩

/-- Matthew 6:29 (Pym 62, 9014). -/
def v0_166 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Sigma, .Omicron, .Lambda, .Omicron, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Tau, .Eta],
    [.Delta, .Omicron, .Xi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Tau, .Omicron],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_166_pair : verseCount .Greek v0_166 = 62 ∧ verseTotal .Greek v0_166 = 9014 := ⟨rfl, rfl⟩

/-- Matthew 6:30 (Pym 111, 11965). -/
def v0_167 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Omicron, .Rho, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Rho, .Omicron, .Upsilon],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Omicron, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Lambda, .Iota, .Beta, .Alpha, .Nu, .Omicron, .Nu],
    [.Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Alpha, .Mu, .Phi, .Iota, .Epsilon, .Nu, .Nu, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omicron, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Iota]
  ]
theorem v0_167_pair : verseCount .Greek v0_167 = 111 ∧ verseTotal .Greek v0_167 = 11965 := ⟨rfl, rfl⟩

/-- Matthew 6:31 (Pym 57, 6410). -/
def v0_168 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Omicron, .Upsilon, .Nu],
    [.Mu, .Epsilon, .Rho, .Iota, .Mu, .Nu, .Eta, .Sigma, .Eta, .Tau, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Iota],
    [.Phi, .Alpha, .Gamma, .Omega, .Mu, .Epsilon, .Nu],
    [.Eta],
    [.Tau, .Iota],
    [.Pi, .Iota, .Omega, .Mu, .Epsilon, .Nu],
    [.Eta],
    [.Tau, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Beta, .Alpha, .Lambda, .Omega, .Mu, .Epsilon, .Theta, .Alpha]
  ]
theorem v0_168_pair : verseCount .Greek v0_168 = 57 ∧ verseTotal .Greek v0_168 = 6410 := ⟨rfl, rfl⟩

/-- Matthew 6:32 (Pym 80, 10721). -/
def v0_169 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Epsilon, .Pi, .Iota, .Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota, .Delta, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Iota, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Chi, .Rho, .Eta, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Alpha, .Nu, .Tau, .Omega, .Nu]
  ]
theorem v0_169_pair : verseCount .Greek v0_169 = 80 ∧ verseTotal .Greek v0_169 = 10721 := ⟨rfl, rfl⟩

/-- Matthew 6:33 (Pym 79, 8347). -/
def v0_170 : VerseOf .Greek := [
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Tau, .Epsilon, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_170_pair : verseCount .Greek v0_170 = 79 ∧ verseTotal .Greek v0_170 = 8347 := ⟨rfl, rfl⟩

/-- Matthew 6:34 (Pym 78, 6635). -/
def v0_171 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Omicron, .Upsilon, .Nu],
    [.Mu, .Epsilon, .Rho, .Iota, .Mu, .Nu, .Eta, .Sigma, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Eta],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Mu, .Epsilon, .Rho, .Iota, .Mu, .Nu, .Eta, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Alpha, .Rho, .Kappa, .Epsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Eta],
    [.Kappa, .Alpha, .Kappa, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_171_pair : verseCount .Greek v0_171 = 78 ∧ verseTotal .Greek v0_171 = 6635 := ⟨rfl, rfl⟩

/-- Matthew 7:1 (Pym 21, 1099). -/
def v0_172 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Kappa, .Rho, .Iota, .Theta, .Eta, .Tau, .Epsilon]
  ]
theorem v0_172_pair : verseCount .Greek v0_172 = 21 ∧ verseTotal .Greek v0_172 = 1099 := ⟨rfl, rfl⟩

/-- Matthew 7:2 (Pym 65, 6878). -/
def v0_173 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Omega],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Rho, .Iota, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Rho, .Iota, .Theta, .Eta, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Omega],
    [.Mu, .Epsilon, .Tau, .Rho, .Omega],
    [.Mu, .Epsilon, .Tau, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Mu, .Epsilon, .Tau, .Rho, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_173_pair : verseCount .Greek v0_173 = 65 ∧ verseTotal .Greek v0_173 = 6878 := ⟨rfl, rfl⟩

/-- Matthew 7:3 (Pym 79, 12650). -/
def v0_174 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Delta, .Epsilon],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Rho, .Phi, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Omega],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omega],
    [.Delta, .Omicron, .Kappa, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Nu, .Omicron, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_174_pair : verseCount .Greek v0_174 = 79 ∧ verseTotal .Greek v0_174 = 12650 := ⟨rfl, rfl⟩

/-- Matthew 7:4 (Pym 81, 14090). -/
def v0_175 : VerseOf .Greek := [
    [.Eta],
    [.Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omega],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega],
    [.Sigma, .Omicron, .Upsilon],
    [.Alpha, .Phi, .Epsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Omega],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Rho, .Phi, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Eta],
    [.Delta, .Omicron, .Kappa, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omega],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_175_pair : verseCount .Greek v0_175 = 81 ∧ verseTotal .Greek v0_175 = 14090 := ⟨rfl, rfl⟩

/-- Matthew 7:5 (Pym 103, 13023). -/
def v0_176 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Tau, .Alpha],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Epsilon],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Kappa, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Delta, .Iota, .Alpha, .Beta, .Lambda, .Epsilon, .Psi, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Rho, .Phi, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_176_pair : verseCount .Greek v0_176 = 103 ∧ verseTotal .Greek v0_176 = 13023 := ⟨rfl, rfl⟩

/-- Matthew 7:6 (Pym 134, 19351). -/
def v0_177 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Delta, .Omega, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Beta, .Alpha, .Lambda, .Eta, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Gamma, .Alpha, .Rho, .Iota, .Tau, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Tau, .Omega, .Nu],
    [.Chi, .Omicron, .Iota, .Rho, .Omega, .Nu],
    [.Mu, .Eta, .Pi, .Omicron, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Pi, .Alpha, .Tau, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Rho, .Alpha, .Phi, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Rho, .Eta, .Xi, .Omega, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_177_pair : verseCount .Greek v0_177 = 134 ∧ verseTotal .Greek v0_177 = 19351 := ⟨rfl, rfl⟩

/-- Matthew 7:7 (Pym 66, 5547). -/
def v0_178 : VerseOf .Greek := [
    [.Alpha, .Iota, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Eta, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Rho, .Omicron, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Omicron, .Iota, .Gamma, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_178_pair : verseCount .Greek v0_178 = 66 ∧ verseTotal .Greek v0_178 = 5547 := ⟨rfl, rfl⟩

/-- Matthew 7:8 (Pym 61, 6580). -/
def v0_179 : VerseOf .Greek := [
    [.Pi, .Alpha, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Alpha, .Iota, .Tau, .Omega, .Nu],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Zeta, .Eta, .Tau, .Omega, .Nu],
    [.Epsilon, .Upsilon, .Rho, .Iota, .Sigma, .Kappa, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Kappa, .Rho, .Omicron, .Upsilon, .Omicron, .Nu, .Tau, .Iota],
    [.Alpha, .Nu, .Omicron, .Iota, .Gamma, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_179_pair : verseCount .Greek v0_179 = 61 ∧ verseTotal .Greek v0_179 = 6580 := ⟨rfl, rfl⟩

/-- Matthew 7:9 (Pym 66, 9676). -/
def v0_180 : VerseOf .Greek := [
    [.Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Omicron, .Nu],
    [.Alpha, .Iota, .Tau, .Eta, .Sigma, .Epsilon, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Lambda, .Iota, .Theta, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_180_pair : verseCount .Greek v0_180 = 66 ∧ verseTotal .Greek v0_180 = 9676 := ⟨rfl, rfl⟩

/-- Matthew 7:10 (Pym 34, 4935). -/
def v0_181 : VerseOf .Greek := [
    [.Eta],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Chi, .Theta, .Upsilon, .Nu],
    [.Alpha, .Iota, .Tau, .Eta, .Sigma, .Epsilon, .Iota],
    [.Mu, .Eta],
    [.Omicron, .Phi, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota, .Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_181_pair : verseCount .Greek v0_181 = 34 ∧ verseTotal .Greek v0_181 = 4935 := ⟨rfl, rfl⟩

/-- Matthew 7:11 (Pym 123, 14000). -/
def v0_182 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Iota],
    [.Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Delta, .Omicron, .Mu, .Alpha, .Tau, .Alpha],
    [.Alpha, .Gamma, .Alpha, .Theta, .Alpha],
    [.Delta, .Iota, .Delta, .Omicron, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Omicron, .Sigma, .Omega],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Gamma, .Alpha, .Theta, .Alpha],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Iota, .Tau, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_182_pair : verseCount .Greek v0_182 = 123 ∧ verseTotal .Greek v0_182 = 14000 := ⟨rfl, rfl⟩

/-- Matthew 7:12 (Pym 102, 11923). -/
def v0_183 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Sigma, .Alpha],
    [.Epsilon, .Alpha, .Nu],
    [.Theta, .Epsilon, .Lambda, .Eta, .Tau, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Omicron, .Iota, .Omega, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v0_183_pair : verseCount .Greek v0_183 = 102 ∧ verseTotal .Greek v0_183 = 11923 := ⟨rfl, rfl⟩

/-- Matthew 7:13 (Pym 116, 12038). -/
def v0_184 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Alpha, .Tau, .Epsilon],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Tau, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Pi, .Upsilon, .Lambda, .Eta, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Lambda, .Alpha, .Tau, .Epsilon, .Iota, .Alpha],
    [.Eta],
    [.Pi, .Upsilon, .Lambda, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Upsilon, .Chi, .Omega, .Rho, .Omicron, .SigmaFinal],
    [.Eta],
    [.Omicron, .Delta, .Omicron, .SigmaFinal],
    [.Eta],
    [.Alpha, .Pi, .Alpha, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Pi, .Omega, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_184_pair : verseCount .Greek v0_184 = 116 ∧ verseTotal .Greek v0_184 = 12038 := ⟨rfl, rfl⟩

/-- Matthew 7:14 (Pym 82, 7249). -/
def v0_185 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Tau, .Epsilon, .Nu, .Eta],
    [.Eta],
    [.Pi, .Upsilon, .Lambda, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Epsilon, .Theta, .Lambda, .Iota, .Mu, .Mu, .Epsilon, .Nu, .Eta],
    [.Eta],
    [.Omicron, .Delta, .Omicron, .SigmaFinal],
    [.Eta],
    [.Alpha, .Pi, .Alpha, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Iota, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v0_185_pair : verseCount .Greek v0_185 = 82 ∧ verseTotal .Greek v0_185 = 7249 := ⟨rfl, rfl⟩

/-- Matthew 7:15 (Pym 94, 13066). -/
def v0_186 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Epsilon, .Nu, .Delta, .Upsilon, .Mu, .Alpha, .Sigma, .Iota],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Omega, .Nu],
    [.Epsilon, .Sigma, .Omega, .Theta, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Lambda, .Upsilon, .Kappa, .Omicron, .Iota],
    [.Alpha, .Rho, .Pi, .Alpha, .Gamma, .Epsilon, .SigmaFinal]
  ]
theorem v0_186_pair : verseCount .Greek v0_186 = 94 ∧ verseTotal .Greek v0_186 = 13066 := ⟨rfl, rfl⟩

/-- Matthew 7:16 (Pym 83, 13253). -/
def v0_187 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Iota],
    [.Sigma, .Upsilon, .Lambda, .Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Alpha, .Kappa, .Alpha, .Nu, .Theta, .Omega, .Nu],
    [.Sigma, .Tau, .Alpha, .Phi, .Upsilon, .Lambda, .Alpha, .SigmaFinal],
    [.Eta],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Rho, .Iota, .Beta, .Omicron, .Lambda, .Omega, .Nu],
    [.Sigma, .Upsilon, .Kappa, .Alpha]
  ]
theorem v0_187_pair : verseCount .Greek v0_187 = 83 ∧ verseTotal .Greek v0_187 = 13253 := ⟨rfl, rfl⟩

/-- Matthew 7:17 (Pym 76, 7272). -/
def v0_188 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Pi, .Alpha, .Nu],
    [.Delta, .Epsilon, .Nu, .Delta, .Rho, .Omicron, .Nu],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Sigma, .Alpha, .Pi, .Rho, .Omicron, .Nu],
    [.Delta, .Epsilon, .Nu, .Delta, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota]
  ]
theorem v0_188_pair : verseCount .Greek v0_188 = 76 ∧ verseTotal .Greek v0_188 = 7272 := ⟨rfl, rfl⟩

/-- Matthew 7:18 (Pym 79, 6807). -/
def v0_189 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Delta, .Epsilon, .Nu, .Delta, .Rho, .Omicron, .Nu],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Delta, .Epsilon, .Nu, .Delta, .Rho, .Omicron, .Nu],
    [.Sigma, .Alpha, .Pi, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Nu]
  ]
theorem v0_189_pair : verseCount .Greek v0_189 = 79 ∧ verseTotal .Greek v0_189 = 6807 := ⟨rfl, rfl⟩

/-- Matthew 7:19 (Pym 56, 3650). -/
def v0_190 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu],
    [.Delta, .Epsilon, .Nu, .Delta, .Rho, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Omicron, .Pi, .Tau, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Upsilon, .Rho],
    [.Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_190_pair : verseCount .Greek v0_190 = 56 ∧ verseTotal .Greek v0_190 = 3650 := ⟨rfl, rfl⟩

/-- Matthew 7:20 (Pym 39, 6751). -/
def v0_191 : VerseOf .Greek := [
    [.Alpha, .Rho, .Alpha],
    [.Gamma, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_191_pair : verseCount .Greek v0_191 = 39 ∧ verseTotal .Greek v0_191 = 6751 := ⟨rfl, rfl⟩

/-- Matthew 7:21 (Pym 107, 13514). -/
def v0_192 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron],
    [.Pi, .Omicron, .Iota, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_192_pair : verseCount .Greek v0_192 = 107 ∧ verseTotal .Greek v0_192 = 13514 := ⟨rfl, rfl⟩

/-- Matthew 7:22 (Pym 138, 15193). -/
def v0_193 : VerseOf .Greek := [
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Omicron, .Upsilon],
    [.Tau, .Omega],
    [.Sigma, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Epsilon, .Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Sigma, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha],
    [.Epsilon, .Xi, .Epsilon, .Beta, .Alpha, .Lambda, .Omicron, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Sigma, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu]
  ]
theorem v0_193_pair : verseCount .Greek v0_193 = 138 ∧ verseTotal .Greek v0_193 = 15193 := ⟨rfl, rfl⟩

/-- Matthew 7:23 (Pym 81, 9429). -/
def v0_194 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Pi, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Gamma, .Nu, .Omega, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Chi, .Omega, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Alpha, .Pi],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Omicron, .Iota],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Nu, .Omicron, .Mu, .Iota, .Alpha, .Nu]
  ]
theorem v0_194_pair : verseCount .Greek v0_194 = 81 ∧ verseTotal .Greek v0_194 = 9429 := ⟨rfl, rfl⟩

/-- Matthew 7:24 (Pym 116, 15641). -/
def v0_195 : VerseOf .Greek := [
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Iota],
    [.Phi, .Rho, .Omicron, .Nu, .Iota, .Mu, .Omega],
    [.Omicron, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Omega, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Alpha, .Nu]
  ]
theorem v0_195_pair : verseCount .Greek v0_195 = 116 ∧ verseTotal .Greek v0_195 = 15641 := ⟨rfl, rfl⟩

/-- Matthew 7:25 (Pym 115, 7954). -/
def v0_196 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Beta, .Eta],
    [.Eta],
    [.Beta, .Rho, .Omicron, .Chi, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Pi, .Omicron, .Tau, .Alpha, .Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Nu, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Epsilon, .Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Pi, .Epsilon, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Tau, .Epsilon, .Theta, .Epsilon, .Mu, .Epsilon, .Lambda, .Iota, .Omega, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Alpha, .Nu]
  ]
theorem v0_196_pair : verseCount .Greek v0_196 = 115 ∧ verseTotal .Greek v0_196 = 7954 := ⟨rfl, rfl⟩

/-- Matthew 7:26 (Pym 110, 15995). -/
def v0_197 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omega, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Pi, .Omicron, .Iota, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Iota],
    [.Mu, .Omega, .Rho, .Omega],
    [.Omicron, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Omega, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Mu, .Mu, .Omicron, .Nu]
  ]
theorem v0_197_pair : verseCount .Greek v0_197 = 110 ∧ verseTotal .Greek v0_197 = 15995 := ⟨rfl, rfl⟩

/-- Matthew 7:27 (Pym 109, 7985). -/
def v0_198 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Beta, .Eta],
    [.Eta],
    [.Beta, .Rho, .Omicron, .Chi, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Pi, .Omicron, .Tau, .Alpha, .Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Nu, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Epsilon, .Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Kappa, .Omicron, .Psi, .Alpha, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Eta],
    [.Pi, .Tau, .Omega, .Sigma, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta]
  ]
theorem v0_198_pair : verseCount .Greek v0_198 = 109 ∧ verseTotal .Greek v0_198 = 7985 := ⟨rfl, rfl⟩

/-- Matthew 7:28 (Pym 80, 10024). -/
def v0_199 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Pi, .Lambda, .Eta, .Sigma, .Sigma, .Omicron, .Nu, .Tau, .Omicron],
    [.Omicron, .Iota],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Delta, .Iota, .Delta, .Alpha, .Chi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_199_pair : verseCount .Greek v0_199 = 80 ∧ verseTotal .Greek v0_199 = 10024 := ⟨rfl, rfl⟩

/-- Matthew 7:29 (Pym 58, 10305). -/
def v0_200 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Chi],
    [.Omega, .SigmaFinal],
    [.Omicron, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_200_pair : verseCount .Greek v0_200 = 58 ∧ verseTotal .Greek v0_200 = 10305 := ⟨rfl, rfl⟩

/-- Matthew 8:1 (Pym 54, 7323). -/
def v0_201 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota]
  ]
theorem v0_201_pair : verseCount .Greek v0_201 = 54 ∧ verseTotal .Greek v0_201 = 7323 := ⟨rfl, rfl⟩

/-- Matthew 8:2 (Pym 72, 7579). -/
def v0_202 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Pi, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Kappa, .Upsilon, .Nu, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Theta, .Epsilon, .Lambda, .Eta, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Alpha, .Iota],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota]
  ]
theorem v0_202_pair : verseCount .Greek v0_202 = 72 ∧ verseTotal .Greek v0_202 = 7579 := ⟨rfl, rfl⟩

/-- Matthew 8:3 (Pym 79, 9554). -/
def v0_203 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha],
    [.Eta, .Psi, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Sigma, .Theta, .Eta, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Sigma, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta],
    [.Lambda, .Epsilon, .Pi, .Rho, .Alpha]
  ]
theorem v0_203_pair : verseCount .Greek v0_203 = 79 ∧ verseTotal .Greek v0_203 = 9554 := ⟨rfl, rfl⟩

/-- Matthew 8:4 (Pym 118, 13074). -/
def v0_204 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Rho, .Alpha],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Iota],
    [.Epsilon, .Iota, .Pi, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Delta, .Epsilon, .Iota, .Xi, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Nu, .Epsilon, .Gamma, .Kappa, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Delta, .Omega, .Rho, .Omicron, .Nu],
    [.Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Tau, .Alpha, .Xi, .Epsilon, .Nu],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_204_pair : verseCount .Greek v0_204 = 118 ∧ verseTotal .Greek v0_204 = 13074 := ⟨rfl, rfl⟩

/-- Matthew 8:5 (Pym 70, 9201). -/
def v0_205 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Phi, .Alpha, .Rho, .Nu, .Alpha, .Omicron, .Upsilon, .Mu],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu, .Tau, .Alpha, .Rho, .Chi, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_205_pair : verseCount .Greek v0_205 = 70 ∧ verseTotal .Greek v0_205 = 9201 := ⟨rfl, rfl⟩

/-- Matthew 8:6 (Pym 68, 6144). -/
def v0_206 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Omicron],
    [.Pi, .Alpha, .Iota, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Beta, .Epsilon, .Beta, .Lambda, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Upsilon, .Tau, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon, .Iota, .Nu, .Omega, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Alpha, .Nu, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_206_pair : verseCount .Greek v0_206 = 68 ∧ verseTotal .Greek v0_206 = 6144 := ⟨rfl, rfl⟩

/-- Matthew 8:7 (Pym 34, 5708). -/
def v0_207 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_207_pair : verseCount .Greek v0_207 = 34 ∧ verseTotal .Greek v0_207 = 5708 := ⟨rfl, rfl⟩

/-- Matthew 8:8 (Pym 110, 9580). -/
def v0_208 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu, .Tau, .Alpha, .Rho, .Chi, .Omicron, .SigmaFinal],
    [.Epsilon, .Phi, .Eta],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Iota, .Kappa, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Tau, .Epsilon, .Gamma, .Eta, .Nu],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Iota, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_208_pair : verseCount .Greek v0_208 = 110 ∧ verseTotal .Greek v0_208 = 9580 := ⟨rfl, rfl⟩

/-- Matthew 8:9 (Pym 143, 21298). -/
def v0_209 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Gamma, .Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Upsilon, .Pi],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Iota, .Omega, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Eta, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omega],
    [.Epsilon, .Rho, .Chi, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota]
  ]
theorem v0_209_pair : verseCount .Greek v0_209 = 143 ∧ verseTotal .Greek v0_209 = 21298 := ⟨rfl, rfl⟩

/-- Matthew 8:10 (Pym 99, 10926). -/
def v0_210 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Alpha, .Rho],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Iota],
    [.Tau, .Omicron, .Sigma, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu]
  ]
theorem v0_210_pair : verseCount .Greek v0_210 = 99 ∧ verseTotal .Greek v0_210 = 10926 := ⟨rfl, rfl⟩

/-- Matthew 8:11 (Pym 111, 11445). -/
def v0_211 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Alpha, .Nu, .Alpha, .Tau, .Omicron, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Upsilon, .Sigma, .Mu, .Omega, .Nu],
    [.Eta, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Kappa, .Lambda, .Iota, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Sigma, .Alpha, .Alpha, .Kappa],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu]
  ]
theorem v0_211_pair : verseCount .Greek v0_211 = 111 ∧ verseTotal .Greek v0_211 = 11445 := ⟨rfl, rfl⟩

/-- Matthew 8:12 (Pym 93, 10270). -/
def v0_212 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Beta, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Sigma, .Kappa, .Omicron, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Xi, .Omega, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Lambda, .Alpha, .Upsilon, .Theta, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Beta, .Rho, .Upsilon, .Gamma, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu, .Tau, .Omega, .Nu]
  ]
theorem v0_212_pair : verseCount .Greek v0_212 = 93 ∧ verseTotal .Greek v0_212 = 10270 := ⟨rfl, rfl⟩

/-- Matthew 8:13 (Pym 81, 9829). -/
def v0_213 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu, .Tau, .Alpha, .Rho, .Chi, .Eta],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta, .Tau, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Theta, .Eta],
    [.Omicron],
    [.Pi, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omega, .Rho, .Alpha],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta]
  ]
theorem v0_213_pair : verseCount .Greek v0_213 = 81 ∧ verseTotal .Greek v0_213 = 9829 := ⟨rfl, rfl⟩

/-- Matthew 8:14 (Pym 78, 7412). -/
def v0_214 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Epsilon, .Nu, .Theta, .Epsilon, .Rho, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Beta, .Epsilon, .Beta, .Lambda, .Eta, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Upsilon, .Rho, .Epsilon, .Sigma, .Sigma, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu]
  ]
theorem v0_214_pair : verseCount .Greek v0_214 = 78 ∧ verseTotal .Greek v0_214 = 7412 := ⟨rfl, rfl⟩

/-- Matthew 8:15 (Pym 68, 7984). -/
def v0_215 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Psi, .Alpha, .Tau, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Eta, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Omicron],
    [.Pi, .Upsilon, .Rho, .Epsilon, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Gamma, .Epsilon, .Rho, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Eta, .Kappa, .Omicron, .Nu, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_215_pair : verseCount .Greek v0_215 = 68 ∧ verseTotal .Greek v0_215 = 7984 := ⟨rfl, rfl⟩

/-- Matthew 8:16 (Pym 114, 12446). -/
def v0_216 : VerseOf .Greek := [
    [.Omicron, .Psi, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Nu],
    [.Tau, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Alpha],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Kappa, .Omega, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu]
  ]
theorem v0_216_pair : verseCount .Greek v0_216 = 114 ∧ verseTotal .Greek v0_216 = 12446 := ⟨rfl, rfl⟩

/-- Matthew 8:17 (Pym 94, 11687). -/
def v0_217 : VerseOf .Greek := [
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Rho, .Eta, .Theta, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Eta, .Sigma, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Nu, .Omicron, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Beta, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Nu]
  ]
theorem v0_217_pair : verseCount .Greek v0_217 = 94 ∧ verseTotal .Greek v0_217 = 11687 := ⟨rfl, rfl⟩

/-- Matthew 8:18 (Pym 62, 6828). -/
def v0_218 : VerseOf .Greek := [
    [.Iota, .Delta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Epsilon, .Rho, .Alpha, .Nu]
  ]
theorem v0_218_pair : verseCount .Greek v0_218 = 62 ∧ verseTotal .Greek v0_218 = 6828 := ⟨rfl, rfl⟩

/-- Matthew 8:19 (Pym 69, 7964). -/
def v0_219 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Alpha, .Pi, .Epsilon, .Rho, .Chi, .Eta]
  ]
theorem v0_219_pair : verseCount .Greek v0_219 = 69 ∧ verseTotal .Greek v0_219 = 7964 := ⟨rfl, rfl⟩

/-- Matthew 8:20 (Pym 121, 17283). -/
def v0_220 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota],
    [.Alpha, .Lambda, .Omega, .Pi, .Epsilon, .Kappa, .Epsilon, .SigmaFinal],
    [.Phi, .Omega, .Lambda, .Epsilon, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Tau, .Epsilon, .Iota, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Kappa, .Eta, .Nu, .Omega, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Pi, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .Nu],
    [.Kappa, .Lambda, .Iota, .Nu, .Eta]
  ]
theorem v0_220_pair : verseCount .Greek v0_220 = 121 ∧ verseTotal .Greek v0_220 = 17283 := ⟨rfl, rfl⟩

/-- Matthew 8:21 (Pym 78, 10432). -/
def v0_221 : VerseOf .Greek := [
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Tau, .Rho, .Epsilon, .Psi, .Omicron, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Alpha, .Psi, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_221_pair : verseCount .Greek v0_221 = 78 ∧ verseTotal .Greek v0_221 = 10432 := ⟨rfl, rfl⟩

/-- Matthew 8:22 (Pym 70, 9900). -/
def v0_222 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Theta, .Alpha, .Psi, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_222_pair : verseCount .Greek v0_222 = 70 ∧ verseTotal .Greek v0_222 = 9900 := ⟨rfl, rfl⟩

/-- Matthew 8:23 (Pym 52, 6452). -/
def v0_223 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Beta, .Alpha, .Nu, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_223_pair : verseCount .Greek v0_223 = 52 ∧ verseTotal .Greek v0_223 = 6452 := ⟨rfl, rfl⟩

/-- Matthew 8:24 (Pym 89, 10570). -/
def v0_224 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Sigma, .Epsilon, .Iota, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Upsilon, .Pi, .Tau, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Upsilon, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Epsilon, .Upsilon, .Delta, .Epsilon, .Nu]
  ]
theorem v0_224_pair : verseCount .Greek v0_224 = 89 ∧ verseTotal .Greek v0_224 = 10570 := ⟨rfl, rfl⟩

/-- Matthew 8:25 (Pym 55, 5332). -/
def v0_225 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Eta, .Gamma, .Epsilon, .Iota, .Rho, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Sigma, .Omega, .Sigma, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Lambda, .Upsilon, .Mu, .Epsilon, .Theta, .Alpha]
  ]
theorem v0_225_pair : verseCount .Greek v0_225 = 55 ∧ verseTotal .Greek v0_225 = 5332 := ⟨rfl, rfl⟩

/-- Matthew 8:26 (Pym 104, 6982). -/
def v0_226 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Iota],
    [.Delta, .Epsilon, .Iota, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omicron, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Iota],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Iota, .Mu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Gamma, .Alpha, .Lambda, .Eta, .Nu, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta]
  ]
theorem v0_226_pair : verseCount .Greek v0_226 = 104 ∧ verseTotal .Greek v0_226 = 6982 := ⟨rfl, rfl⟩

/-- Matthew 8:27 (Pym 86, 9335). -/
def v0_227 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota],
    [.Epsilon, .Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Sigma, .Alpha, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Omicron, .Tau, .Alpha, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Epsilon, .Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Upsilon, .Pi, .Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_227_pair : verseCount .Greek v0_227 = 86 ∧ verseTotal .Greek v0_227 = 9335 := ⟨rfl, rfl⟩

/-- Matthew 8:28 (Pym 157, 19281). -/
def v0_228 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Epsilon, .Rho, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Chi, .Omega, .Rho, .Alpha, .Nu],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Alpha, .Delta, .Alpha, .Rho, .Eta, .Nu, .Omega, .Nu],
    [.Upsilon, .Pi, .Eta, .Nu, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Upsilon, .Omicron],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omega, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Chi, .Alpha, .Lambda, .Epsilon, .Pi, .Omicron, .Iota],
    [.Lambda, .Iota, .Alpha, .Nu],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Mu, .Eta],
    [.Iota, .Sigma, .Chi, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta, .SigmaFinal]
  ]
theorem v0_228_pair : verseCount .Greek v0_228 = 157 ∧ verseTotal .Greek v0_228 = 19281 := ⟨rfl, rfl⟩

/-- Matthew 8:29 (Pym 74, 6449). -/
def v0_229 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Xi, .Alpha, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Iota],
    [.Eta, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Upsilon, .Iota, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Eta, .Lambda, .Theta, .Epsilon, .SigmaFinal],
    [.Omega, .Delta, .Epsilon],
    [.Pi, .Rho, .Omicron],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Sigma, .Alpha, .Nu, .Iota, .Sigma, .Alpha, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_229_pair : verseCount .Greek v0_229 = 74 ∧ verseTotal .Greek v0_229 = 6449 := ⟨rfl, rfl⟩

/-- Matthew 8:30 (Pym 43, 5113). -/
def v0_230 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Mu, .Alpha, .Kappa, .Rho, .Alpha, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Epsilon, .Lambda, .Eta],
    [.Chi, .Omicron, .Iota, .Rho, .Omega, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Beta, .Omicron, .Sigma, .Kappa, .Omicron, .Mu, .Epsilon, .Nu, .Eta]
  ]
theorem v0_230_pair : verseCount .Greek v0_230 = 43 ∧ verseTotal .Greek v0_230 = 5113 := ⟨rfl, rfl⟩

/-- Matthew 8:31 (Pym 85, 7792). -/
def v0_231 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Epsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Omicron, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Epsilon, .Lambda, .Eta, .Nu],
    [.Tau, .Omega, .Nu],
    [.Chi, .Omicron, .Iota, .Rho, .Omega, .Nu]
  ]
theorem v0_231_pair : verseCount .Greek v0_231 = 85 ∧ verseTotal .Greek v0_231 = 7792 := ⟨rfl, rfl⟩

/-- Matthew 8:32 (Pym 131, 12159). -/
def v0_232 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Chi, .Omicron, .Iota, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Omega, .Rho, .Mu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Eta],
    [.Alpha, .Gamma, .Epsilon, .Lambda, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Rho, .Eta, .Mu, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Delta, .Alpha, .Sigma, .Iota, .Nu]
  ]
theorem v0_232_pair : verseCount .Greek v0_232 = 131 ∧ verseTotal .Greek v0_232 = 12159 := ⟨rfl, rfl⟩

/-- Matthew 8:33 (Pym 80, 6940). -/
def v0_233 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Beta, .Omicron, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Phi, .Upsilon, .Gamma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Alpha, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu]
  ]
theorem v0_233_pair : verseCount .Greek v0_233 = 80 ∧ verseTotal .Greek v0_233 = 6940 := ⟨rfl, rfl⟩

/-- Matthew 8:34 (Pym 95, 11836). -/
def v0_234 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Eta],
    [.Pi, .Omicron, .Lambda, .Iota, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Nu, .Tau, .Eta, .Sigma, .Iota, .Nu],
    [.Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Nu],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha, .Beta, .Eta],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Rho, .Iota, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_234_pair : verseCount .Greek v0_234 = 95 ∧ verseTotal .Greek v0_234 = 11836 := ⟨rfl, rfl⟩

/-- Matthew 9:1 (Pym 51, 2285). -/
def v0_235 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Beta, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu],
    [.Delta, .Iota, .Epsilon, .Pi, .Epsilon, .Rho, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Iota, .Delta, .Iota, .Alpha, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu]
  ]
theorem v0_235_pair : verseCount .Greek v0_235 = 51 ∧ verseTotal .Greek v0_235 = 2285 := ⟨rfl, rfl⟩

/-- Matthew 9:2 (Pym 129, 15178). -/
def v0_236 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Phi, .Epsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Upsilon, .Tau, .Iota, .Kappa, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Kappa, .Lambda, .Iota, .Nu, .Eta, .SigmaFinal],
    [.Beta, .Epsilon, .Beta, .Lambda, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omega, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Upsilon, .Tau, .Iota, .Kappa, .Omega],
    [.Theta, .Alpha, .Rho, .Sigma, .Epsilon, .Iota],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omicron, .Nu],
    [.Alpha, .Phi, .Iota, .Epsilon, .Nu, .Tau, .Alpha, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Iota]
  ]
theorem v0_236_pair : verseCount .Greek v0_236 = 129 ∧ verseTotal .Greek v0_236 = 15178 := ⟨rfl, rfl⟩

/-- Matthew 9:3 (Pym 53, 6593). -/
def v0_237 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Epsilon, .Iota]
  ]
theorem v0_237_pair : verseCount .Greek v0_237 = 53 ∧ verseTotal .Greek v0_237 = 6593 := ⟨rfl, rfl⟩

/-- Matthew 9:4 (Pym 77, 8752). -/
def v0_238 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omega, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Theta, .Upsilon, .Mu, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Iota, .Nu, .Alpha, .Tau, .Iota],
    [.Epsilon, .Nu, .Theta, .Upsilon, .Mu, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_238_pair : verseCount .Greek v0_238 = 77 ∧ verseTotal .Greek v0_238 = 8752 := ⟨rfl, rfl⟩

/-- Matthew 9:5 (Pym 73, 5978). -/
def v0_239 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Upsilon, .Kappa, .Omicron, .Pi, .Omega, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Iota, .Nu],
    [.Alpha, .Phi, .Iota, .Epsilon, .Nu, .Tau, .Alpha, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Iota],
    [.Eta],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota]
  ]
theorem v0_239_pair : verseCount .Greek v0_239 = 73 ∧ verseTotal .Greek v0_239 = 5978 := ⟨rfl, rfl⟩

/-- Matthew 9:6 (Pym 133, 14641). -/
def v0_240 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Delta, .Eta, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Alpha, .Phi, .Iota, .Epsilon, .Nu, .Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Upsilon, .Tau, .Iota, .Kappa, .Omega],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Lambda, .Iota, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_240_pair : verseCount .Greek v0_240 = 133 ∧ verseTotal .Greek v0_240 = 14641 := ⟨rfl, rfl⟩

/-- Matthew 9:7 (Pym 34, 2577). -/
def v0_241 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_241_pair : verseCount .Greek v0_241 = 34 ∧ verseTotal .Greek v0_241 = 2577 := ⟨rfl, rfl⟩

/-- Matthew 9:8 (Pym 81, 8017). -/
def v0_242 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Phi, .Omicron, .Beta, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omicron, .Xi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Iota, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_242_pair : verseCount .Greek v0_242 = 81 ∧ verseTotal .Greek v0_242 = 8017 := ⟨rfl, rfl⟩

/-- Matthew 9:9 (Pym 125, 11383). -/
def v0_243 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Omega, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Tau, .Epsilon, .Lambda, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Mu, .Alpha, .Theta, .Theta, .Alpha, .Iota, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_243_pair : verseCount .Greek v0_243 = 125 ∧ verseTotal .Greek v0_243 = 11383 := ⟨rfl, rfl⟩

/-- Matthew 9:10 (Pym 114, 12119). -/
def v0_244 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Alpha, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Tau, .Epsilon, .Lambda, .Omega, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Nu, .Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Tau, .Omicron],
    [.Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_244_pair : verseCount .Greek v0_244 = 114 ∧ verseTotal .Greek v0_244 = 12119 := ⟨rfl, rfl⟩

/-- Matthew 9:11 (Pym 96, 12283). -/
def v0_245 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Tau, .Epsilon, .Lambda, .Omega, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omega, .Nu],
    [.Epsilon, .Sigma, .Theta, .Iota, .Epsilon, .Iota],
    [.Omicron],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_245_pair : verseCount .Greek v0_245 = 96 ∧ verseTotal .Greek v0_245 = 12283 := ⟨rfl, rfl⟩

/-- Matthew 9:12 (Pym 65, 8901). -/
def v0_246 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Upsilon],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Iota, .Sigma, .Chi, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Iota, .Alpha, .Tau, .Rho, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Omicron, .Iota],
    [.Kappa, .Alpha, .Kappa, .Omega, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_246_pair : verseCount .Greek v0_246 = 65 ∧ verseTotal .Greek v0_246 = 8901 := ⟨rfl, rfl⟩

/-- Matthew 9:13 (Pym 85, 8520). -/
def v0_247 : VerseOf .Greek := [
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Mu, .Alpha, .Theta, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_247_pair : verseCount .Greek v0_247 = 85 ∧ verseTotal .Greek v0_247 = 8520 := ⟨rfl, rfl⟩

/-- Matthew 9:14 (Pym 110, 12486). -/
def v0_248 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Nu, .Eta, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Nu, .Eta, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_248_pair : verseCount .Greek v0_248 = 110 ∧ verseTotal .Greek v0_248 = 12486 := ⟨rfl, rfl⟩

/-- Matthew 9:15 (Pym 144, 18774). -/
def v0_249 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Delta, .Upsilon, .Nu, .Alpha, .Nu, .Tau, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Upsilon, .Mu, .Phi, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Nu, .Theta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Phi],
    [.Omicron, .Sigma, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Nu, .Upsilon, .Mu, .Phi, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Alpha, .Pi, .Alpha, .Rho, .Theta, .Eta],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron],
    [.Nu, .Upsilon, .Mu, .Phi, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Nu, .Eta, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_249_pair : verseCount .Greek v0_249 = 144 ∧ verseTotal .Greek v0_249 = 18774 := ⟨rfl, rfl⟩

/-- Matthew 9:16 (Pym 110, 11919). -/
def v0_250 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Epsilon, .Pi, .Iota, .Beta, .Lambda, .Eta, .Mu, .Alpha],
    [.Rho, .Alpha, .Kappa, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Nu, .Alpha, .Phi, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Omega],
    [.Pi, .Alpha, .Lambda, .Alpha, .Iota, .Omega],
    [.Alpha, .Iota, .Rho, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .Nu],
    [.Sigma, .Chi, .Iota, .Sigma, .Mu, .Alpha],
    [.Gamma, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_250_pair : verseCount .Greek v0_250 = 110 ∧ verseTotal .Greek v0_250 = 11919 := ⟨rfl, rfl⟩

/-- Matthew 9:17 (Pym 162, 13967). -/
def v0_251 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota, .Nu, .Omicron, .Nu],
    [.Nu, .Epsilon, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Sigma, .Kappa, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Lambda, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Gamma, .Epsilon],
    [.Rho, .Eta, .Gamma, .Nu, .Upsilon, .Nu, .Tau, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Sigma, .Kappa, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Omicron, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Chi, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Sigma, .Kappa, .Omicron, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Lambda, .Upsilon, .Nu, .Tau, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota, .Nu, .Omicron, .Nu],
    [.Nu, .Epsilon, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Sigma, .Kappa, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Mu, .Phi, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Sigma, .Upsilon, .Nu, .Tau, .Eta, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_251_pair : verseCount .Greek v0_251 = 162 ∧ verseTotal .Greek v0_251 = 13967 := ⟨rfl, rfl⟩

/-- Matthew 9:18 (Pym 133, 18631). -/
def v0_252 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Chi, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Kappa, .Upsilon, .Nu, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Eta],
    [.Theta, .Upsilon, .Gamma, .Alpha, .Tau, .Eta, .Rho],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Tau, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Theta, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Zeta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_252_pair : verseCount .Greek v0_252 = 133 ∧ verseTotal .Greek v0_252 = 18631 := ⟨rfl, rfl⟩

/-- Matthew 9:19 (Pym 48, 5100). -/
def v0_253 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_253_pair : verseCount .Greek v0_253 = 48 ∧ verseTotal .Greek v0_253 = 5100 := ⟨rfl, rfl⟩

/-- Matthew 9:20 (Pym 81, 10275). -/
def v0_254 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Alpha, .Iota, .Mu, .Omicron, .Rho, .Rho, .Omicron, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Epsilon, .Tau, .Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Omicron, .Pi, .Iota, .Sigma, .Theta, .Epsilon, .Nu],
    [.Eta, .Psi, .Alpha, .Tau, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Rho, .Alpha, .Sigma, .Pi, .Epsilon, .Delta, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_254_pair : verseCount .Greek v0_254 = 81 ∧ verseTotal .Greek v0_254 = 10275 := ⟨rfl, rfl⟩

/-- Matthew 9:21 (Pym 54, 6969). -/
def v0_255 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Alpha, .Psi, .Omega, .Mu, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Theta, .Eta, .Sigma, .Omicron, .Mu, .Alpha, .Iota]
  ]
theorem v0_255_pair : verseCount .Greek v0_255 = 54 ∧ verseTotal .Greek v0_255 = 6969 := ⟨rfl, rfl⟩

/-- Matthew 9:22 (Pym 96, 11773). -/
def v0_256 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Tau, .Rho, .Alpha, .Phi, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Theta, .Alpha, .Rho, .Sigma, .Epsilon, .Iota],
    [.Theta, .Upsilon, .Gamma, .Alpha, .Tau, .Epsilon, .Rho],
    [.Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Sigma, .Epsilon, .Sigma, .Omega, .Kappa, .Epsilon, .Nu],
    [.Sigma, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Omega, .Theta, .Eta],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Omega, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta, .SigmaFinal]
  ]
theorem v0_256_pair : verseCount .Greek v0_256 = 96 ∧ verseTotal .Greek v0_256 = 11773 := ⟨rfl, rfl⟩

/-- Matthew 9:23 (Pym 79, 10120). -/
def v0_257 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Lambda, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu],
    [.Theta, .Omicron, .Rho, .Upsilon, .Beta, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu]
  ]
theorem v0_257_pair : verseCount .Greek v0_257 = 79 ∧ verseTotal .Greek v0_257 = 10120 := ⟨rfl, rfl⟩

/-- Matthew 9:24 (Pym 68, 6568). -/
def v0_258 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Nu, .Alpha, .Chi, .Omega, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Kappa, .Omicron, .Rho, .Alpha, .Sigma, .Iota, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Upsilon, .Delta, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Gamma, .Epsilon, .Lambda, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_258_pair : verseCount .Greek v0_258 = 68 ∧ verseTotal .Greek v0_258 = 6568 := ⟨rfl, rfl⟩

/-- Matthew 9:25 (Pym 69, 6806). -/
def v0_259 : VerseOf .Greek := [
    [.Omicron, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Epsilon, .Xi, .Epsilon, .Beta, .Lambda, .Eta, .Theta, .Eta],
    [.Omicron],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Gamma, .Epsilon, .Rho, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Kappa, .Omicron, .Rho, .Alpha, .Sigma, .Iota, .Omicron, .Nu]
  ]
theorem v0_259_pair : verseCount .Greek v0_259 = 69 ∧ verseTotal .Greek v0_259 = 6806 := ⟨rfl, rfl⟩

/-- Matthew 9:26 (Pym 39, 2411). -/
def v0_260 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Eta],
    [.Phi, .Eta, .Mu, .Eta],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta, .Nu]
  ]
theorem v0_260_pair : verseCount .Greek v0_260 = 39 ∧ verseTotal .Greek v0_260 = 2411 := ⟨rfl, rfl⟩

/-- Matthew 9:27 (Pym 89, 9587). -/
def v0_261 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Omicron, .Nu, .Tau, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Upsilon, .Omicron],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .Iota],
    [.Kappa, .Rho, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Sigma, .Omicron, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Upsilon, .Iota, .Epsilon],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta]
  ]
theorem v0_261_pair : verseCount .Greek v0_261 = 89 ∧ verseTotal .Greek v0_261 = 9587 := ⟨rfl, rfl⟩

/-- Matthew 9:28 (Pym 114, 13323). -/
def v0_262 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Iota],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Nu, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon]
  ]
theorem v0_262_pair : verseCount .Greek v0_262 = 114 ∧ verseTotal .Greek v0_262 = 13323 := ⟨rfl, rfl⟩

/-- Matthew 9:29 (Pym 59, 11146). -/
def v0_263 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Eta, .Psi, .Alpha, .Tau, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta, .Tau, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_263_pair : verseCount .Greek v0_263 = 59 ∧ verseTotal .Greek v0_263 = 11146 := ⟨rfl, rfl⟩

/-- Matthew 9:30 (Pym 79, 10149). -/
def v0_264 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu, .Epsilon, .Omega, .Chi, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Iota],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Epsilon, .Beta, .Rho, .Iota, .Mu, .Eta, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Omicron, .Rho, .Alpha, .Tau, .Epsilon],
    [.Mu, .Eta, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Omega]
  ]
theorem v0_264_pair : verseCount .Greek v0_264 = 79 ∧ verseTotal .Greek v0_264 = 10149 := ⟨rfl, rfl⟩

/-- Matthew 9:31 (Pym 44, 3052). -/
def v0_265 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Phi, .Eta, .Mu, .Iota, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Omicron, .Lambda, .Eta],
    [.Tau, .Eta],
    [.Gamma, .Eta],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta]
  ]
theorem v0_265_pair : verseCount .Greek v0_265 = 44 ∧ verseTotal .Greek v0_265 = 3052 := ⟨rfl, rfl⟩

/-- Matthew 9:32 (Pym 64, 8994). -/
def v0_266 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Xi, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Kappa, .Omega, .Phi, .Omicron, .Nu],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu]
  ]
theorem v0_266_pair : verseCount .Greek v0_266 = 64 ∧ verseTotal .Greek v0_266 = 8994 := ⟨rfl, rfl⟩

/-- Matthew 9:33 (Pym 95, 11177). -/
def v0_267 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Beta, .Lambda, .Eta, .Theta, .Epsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Kappa, .Omega, .Phi, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Pi, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Phi, .Alpha, .Nu, .Eta],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda]
  ]
theorem v0_267_pair : verseCount .Greek v0_267 = 95 ∧ verseTotal .Greek v0_267 = 11177 := ⟨rfl, rfl⟩

/-- Matthew 9:34 (Pym 60, 6215). -/
def v0_268 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Iota],
    [.Tau, .Omega, .Nu],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omega, .Nu],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Tau, .Alpha],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha]
  ]
theorem v0_268_pair : verseCount .Greek v0_268 = 60 ∧ verseTotal .Greek v0_268 = 6215 := ⟨rfl, rfl⟩

/-- Matthew 9:35 (Pym 145, 15587). -/
def v0_269 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Eta, .Gamma, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Omega, .Mu, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Nu, .Omicron, .Sigma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Mu, .Alpha, .Lambda, .Alpha, .Kappa, .Iota, .Alpha, .Nu]
  ]
theorem v0_269_pair : verseCount .Greek v0_269 = 145 ∧ verseTotal .Greek v0_269 = 15587 := ⟨rfl, rfl⟩

/-- Matthew 9:36 (Pym 93, 10984). -/
def v0_270 : VerseOf .Greek := [
    [.Iota, .Delta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Pi, .Lambda, .Alpha, .Gamma, .Chi, .Nu, .Iota, .Sigma, .Theta, .Eta],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Sigma, .Kappa, .Upsilon, .Lambda, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Rho, .Iota, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Omega, .Sigma, .Epsilon, .Iota],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Alpha],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Pi, .Omicron, .Iota, .Mu, .Epsilon, .Nu, .Alpha]
  ]
theorem v0_270_pair : verseCount .Greek v0_270 = 93 ∧ verseTotal .Greek v0_270 = 10984 := ⟨rfl, rfl⟩

/-- Matthew 9:37 (Pym 60, 5329). -/
def v0_271 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron],
    [.Mu, .Epsilon, .Nu],
    [.Theta, .Epsilon, .Rho, .Iota, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Upsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Tau, .Alpha, .Iota],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omicron, .Iota]
  ]
theorem v0_271_pair : verseCount .Greek v0_271 = 60 ∧ verseTotal .Greek v0_271 = 5329 := ⟨rfl, rfl⟩

/-- Matthew 9:38 (Pym 66, 8349). -/
def v0_272 : VerseOf .Greek := [
    [.Delta, .Epsilon, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Rho, .Iota, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Eta],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Rho, .Iota, .Sigma, .Mu, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_272_pair : verseCount .Greek v0_272 = 66 ∧ verseTotal .Greek v0_272 = 8349 := ⟨rfl, rfl⟩

/-- Matthew 10:1 (Pym 134, 14450). -/
def v0_273 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Omega, .Nu],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Nu, .Omicron, .Sigma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Mu, .Alpha, .Lambda, .Alpha, .Kappa, .Iota, .Alpha, .Nu]
  ]
theorem v0_273_pair : verseCount .Greek v0_273 = 134 ∧ verseTotal .Greek v0_273 = 14450 := ⟨rfl, rfl⟩

/-- Matthew 10:2 (Pym 132, 18033). -/
def v0_274 : VerseOf .Greek := [
    [.Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Zeta, .Epsilon, .Beta, .Epsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_274_pair : verseCount .Greek v0_274 = 132 ∧ verseTotal .Greek v0_274 = 18033 := ⟨rfl, rfl⟩

/-- Matthew 10:3 (Pym 76, 7783). -/
def v0_275 : VerseOf .Greek := [
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Rho, .Theta, .Omicron, .Lambda, .Omicron, .Mu, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Theta, .Omega, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Theta, .Theta, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Tau, .Epsilon, .Lambda, .Omega, .Nu, .Eta, .SigmaFinal],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Phi, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Alpha, .Delta, .Delta, .Alpha, .Iota, .Omicron, .SigmaFinal]
  ]
theorem v0_275_pair : verseCount .Greek v0_275 = 76 ∧ verseTotal .Greek v0_275 = 7783 := ⟨rfl, rfl⟩

/-- Matthew 10:4 (Pym 52, 5786). -/
def v0_276 : VerseOf .Greek := [
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Omicron],
    [.Kappa, .Alpha, .Nu, .Alpha, .Nu, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Iota, .Sigma, .Kappa, .Alpha, .Rho, .Iota, .Omega, .Tau, .Eta, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_276_pair : verseCount .Greek v0_276 = 52 ∧ verseTotal .Greek v0_276 = 5786 := ⟨rfl, rfl⟩

/-- Matthew 10:5 (Pym 109, 11908). -/
def v0_277 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Mu, .Eta],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Eta, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Sigma, .Alpha, .Mu, .Alpha, .Rho, .Iota, .Tau, .Omega, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Eta, .Tau, .Epsilon]
  ]
theorem v0_277_pair : verseCount .Greek v0_277 = 109 ∧ verseTotal .Greek v0_277 = 11908 := ⟨rfl, rfl⟩

/-- Matthew 10:6 (Pym 52, 5011). -/
def v0_278 : VerseOf .Greek := [
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Delta, .Epsilon],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omega, .Lambda, .Omicron, .Tau, .Alpha],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda]
  ]
theorem v0_278_pair : verseCount .Greek v0_278 = 52 ∧ verseTotal .Greek v0_278 = 5011 := ⟨rfl, rfl⟩

/-- Matthew 10:7 (Pym 59, 6177). -/
def v0_279 : VerseOf .Greek := [
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Gamma, .Gamma, .Iota, .Kappa, .Epsilon, .Nu],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu]
  ]
theorem v0_279_pair : verseCount .Greek v0_279 = 59 ∧ verseTotal .Greek v0_279 = 6177 := ⟨rfl, rfl⟩

/-- Matthew 10:8 (Pym 93, 8048). -/
def v0_280 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Tau, .Epsilon],
    [.Lambda, .Epsilon, .Pi, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Tau, .Epsilon],
    [.Delta, .Omega, .Rho, .Epsilon, .Alpha, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Epsilon],
    [.Delta, .Omega, .Rho, .Epsilon, .Alpha, .Nu],
    [.Delta, .Omicron, .Tau, .Epsilon]
  ]
theorem v0_280_pair : verseCount .Greek v0_280 = 93 ∧ verseTotal .Greek v0_280 = 8048 := ⟨rfl, rfl⟩

/-- Matthew 10:9 (Pym 52, 6891). -/
def v0_281 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Kappa, .Tau, .Eta, .Sigma, .Eta, .Sigma, .Theta, .Epsilon],
    [.Chi, .Rho, .Upsilon, .Sigma, .Omicron, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Omicron, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Chi, .Alpha, .Lambda, .Kappa, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Zeta, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_281_pair : verseCount .Greek v0_281 = 52 ∧ verseTotal .Greek v0_281 = 6891 := ⟨rfl, rfl⟩

/-- Matthew 10:10 (Pym 81, 8422). -/
def v0_282 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Pi, .Eta, .Rho, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Delta, .Upsilon, .Omicron],
    [.Chi, .Iota, .Tau, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Upsilon, .Pi, .Omicron, .Delta, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Rho, .Alpha, .Beta, .Delta, .Omicron, .Nu],
    [.Alpha, .Xi, .Iota, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Tau, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Tau, .Rho, .Omicron, .Phi, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_282_pair : verseCount .Greek v0_282 = 81 ∧ verseTotal .Greek v0_282 = 8422 := ⟨rfl, rfl⟩

/-- Matthew 10:11 (Pym 81, 7068). -/
def v0_283 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Delta],
    [.Alpha, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Eta],
    [.Kappa, .Omega, .Mu, .Eta, .Nu],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Xi, .Epsilon, .Tau, .Alpha, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Alpha, .Xi, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota],
    [.Mu, .Epsilon, .Iota, .Nu, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Eta, .Tau, .Epsilon]
  ]
theorem v0_283_pair : verseCount .Greek v0_283 = 81 ∧ verseTotal .Greek v0_283 = 7068 := ⟨rfl, rfl⟩

/-- Matthew 10:12 (Pym 40, 3364). -/
def v0_284 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v0_284_pair : verseCount .Greek v0_284 = 40 ∧ verseTotal .Greek v0_284 = 3364 := ⟨rfl, rfl⟩

/-- Matthew 10:13 (Pym 86, 8916). -/
def v0_285 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Epsilon, .Nu],
    [.Eta],
    [.Eta],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Alpha, .Xi, .Iota, .Alpha],
    [.Epsilon, .Lambda, .Theta, .Alpha, .Tau, .Omega],
    [.Eta],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Eta],
    [.Alpha, .Xi, .Iota, .Alpha],
    [.Eta],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Rho, .Alpha, .Phi, .Eta, .Tau, .Omega]
  ]
theorem v0_285_pair : verseCount .Greek v0_285 = 86 ∧ verseTotal .Greek v0_285 = 8916 := ⟨rfl, rfl⟩

/-- Matthew 10:14 (Pym 118, 15272). -/
def v0_286 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Nu],
    [.Mu, .Eta],
    [.Delta, .Epsilon, .Xi, .Eta, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Eta],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Xi, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Tau, .Iota, .Nu, .Alpha, .Xi, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Nu, .Iota, .Omicron, .Rho, .Tau, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Delta, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_286_pair : verseCount .Greek v0_286 = 118 ∧ verseTotal .Greek v0_286 = 15272 := ⟨rfl, rfl⟩

/-- Matthew 10:15 (Pym 76, 7586). -/
def v0_287 : VerseOf .Greek := [
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Nu, .Epsilon, .Kappa, .Tau, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Gamma, .Eta],
    [.Sigma, .Omicron, .Delta, .Omicron, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Omicron, .Mu, .Omicron, .Rho, .Rho, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Eta],
    [.Tau, .Eta],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta]
  ]
theorem v0_287_pair : verseCount .Greek v0_287 = 76 ∧ verseTotal .Greek v0_287 = 7586 := ⟨rfl, rfl⟩

/-- Matthew 10:16 (Pym 92, 12990). -/
def v0_288 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Lambda, .Lambda, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omega],
    [.Lambda, .Upsilon, .Kappa, .Omega, .Nu],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Phi, .Rho, .Omicron, .Nu, .Iota, .Mu, .Omicron, .Iota],
    [.Omega, .SigmaFinal],
    [.Omicron, .Iota],
    [.Omicron, .Phi, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Epsilon, .Rho, .Alpha, .Iota, .Omicron, .Iota],
    [.Omega, .SigmaFinal],
    [.Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Tau, .Epsilon, .Rho, .Alpha, .Iota]
  ]
theorem v0_288_pair : verseCount .Greek v0_288 = 92 ∧ verseTotal .Greek v0_288 = 12990 := ⟨rfl, rfl⟩

/-- Matthew 10:17 (Pym 96, 14952). -/
def v0_289 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omega, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Delta, .Rho, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Sigma, .Tau, .Iota, .Gamma, .Omega, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_289_pair : verseCount .Greek v0_289 = 96 ∧ verseTotal .Greek v0_289 = 14952 := ⟨rfl, rfl⟩

/-- Matthew 10:18 (Pym 78, 5895). -/
def v0_290 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Eta, .Gamma, .Epsilon, .Mu, .Omicron, .Nu, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Chi, .Theta, .Eta, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_290_pair : verseCount .Greek v0_290 = 78 ∧ verseTotal .Greek v0_290 = 5895 := ⟨rfl, rfl⟩

/-- Matthew 10:19 (Pym 85, 8576). -/
def v0_291 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omega, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Mu, .Eta],
    [.Mu, .Epsilon, .Rho, .Iota, .Mu, .Nu, .Eta, .Sigma, .Eta, .Tau, .Epsilon],
    [.Pi, .Omega, .SigmaFinal],
    [.Eta],
    [.Tau, .Iota],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Eta, .Tau, .Epsilon],
    [.Delta, .Omicron, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Tau, .Eta],
    [.Omega, .Rho, .Alpha],
    [.Tau, .Iota],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Eta, .Tau, .Epsilon]
  ]
theorem v0_291_pair : verseCount .Greek v0_291 = 85 ∧ verseTotal .Greek v0_291 = 8576 := ⟨rfl, rfl⟩

/-- Matthew 10:20 (Pym 64, 8230). -/
def v0_292 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Omicron, .Iota],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_292_pair : verseCount .Greek v0_292 = 64 ∧ verseTotal .Greek v0_292 = 8230 := ⟨rfl, rfl⟩

/-- Matthew 10:21 (Pym 101, 10000). -/
def v0_293 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Delta, .Epsilon],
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
theorem v0_293_pair : verseCount .Greek v0_293 = 101 ∧ verseTotal .Greek v0_293 = 10000 := ⟨rfl, rfl⟩

/-- Matthew 10:22 (Pym 75, 8635). -/
def v0_294 : VerseOf .Greek := [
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
theorem v0_294_pair : verseCount .Greek v0_294 = 75 ∧ verseTotal .Greek v0_294 = 8635 := ⟨rfl, rfl⟩

/-- Matthew 10:23 (Pym 121, 15849). -/
def v0_295 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Omega, .Kappa, .Omega, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta],
    [.Phi, .Epsilon, .Upsilon, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Alpha, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Eta, .Tau, .Epsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Nu],
    [.Epsilon, .Lambda, .Theta, .Eta],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon]
  ]
theorem v0_295_pair : verseCount .Greek v0_295 = 121 ∧ verseTotal .Greek v0_295 = 15849 := ⟨rfl, rfl⟩

/-- Matthew 10:24 (Pym 60, 7095). -/
def v0_296 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_296_pair : verseCount .Greek v0_296 = 60 ∧ verseTotal .Greek v0_296 = 7095 := ⟨rfl, rfl⟩

/-- Matthew 10:25 (Pym 132, 15735). -/
def v0_297 : VerseOf .Greek := [
    [.Alpha, .Rho, .Kappa, .Epsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Eta],
    [.Iota, .Nu, .Alpha],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Omicron],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Epsilon, .Sigma, .Pi, .Omicron, .Tau, .Eta, .Nu],
    [.Beta, .Epsilon, .Epsilon, .Lambda, .Zeta, .Epsilon, .Beta, .Omicron, .Upsilon, .Lambda],
    [.Epsilon, .Pi, .Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Nu],
    [.Pi, .Omicron, .Sigma, .Omega],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Kappa, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_297_pair : verseCount .Greek v0_297 = 132 ∧ verseTotal .Greek v0_297 = 15735 := ⟨rfl, rfl⟩

/-- Matthew 10:26 (Pym 87, 10142). -/
def v0_298 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Omicron, .Upsilon, .Nu],
    [.Phi, .Omicron, .Beta, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Epsilon, .Kappa, .Alpha, .Lambda, .Upsilon, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Omicron],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Phi, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Rho, .Upsilon, .Pi, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Omicron, .Upsilon],
    [.Gamma, .Nu, .Omega, .Sigma, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_298_pair : verseCount .Greek v0_298 = 87 ∧ verseTotal .Greek v0_298 = 10142 := ⟨rfl, rfl⟩

/-- Matthew 10:27 (Pym 73, 11829). -/
def v0_299 : VerseOf .Greek := [
    [.Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Kappa, .Omicron, .Tau, .Iota, .Alpha],
    [.Epsilon, .Iota, .Pi, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Phi, .Omega, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Eta, .Rho, .Upsilon, .Xi, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega, .Nu],
    [.Delta, .Omega, .Mu, .Alpha, .Tau, .Omega, .Nu]
  ]
theorem v0_299_pair : verseCount .Greek v0_299 = 73 ∧ verseTotal .Greek v0_299 = 11829 := ⟨rfl, rfl⟩

/-- Matthew 10:28 (Pym 128, 15113). -/
def v0_300 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Phi, .Omicron, .Beta, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Nu, .Nu, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Delta, .Epsilon],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Mu, .Eta],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Phi, .Omicron, .Beta, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Delta, .Epsilon],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Gamma, .Epsilon, .Epsilon, .Nu, .Nu, .Eta]
  ]
theorem v0_300_pair : verseCount .Greek v0_300 = 128 ∧ verseTotal .Greek v0_300 = 15113 := ⟨rfl, rfl⟩

/-- Matthew 10:29 (Pym 79, 11426). -/
def v0_301 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Delta, .Upsilon, .Omicron],
    [.Sigma, .Tau, .Rho, .Omicron, .Upsilon, .Theta, .Iota, .Alpha],
    [.Alpha, .Sigma, .Sigma, .Alpha, .Rho, .Iota, .Omicron, .Upsilon],
    [.Pi, .Omega, .Lambda, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon],
    [.Pi, .Epsilon, .Sigma, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Alpha, .Nu, .Epsilon, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_301_pair : verseCount .Greek v0_301 = 79 ∧ verseTotal .Greek v0_301 = 11426 := ⟨rfl, rfl⟩

/-- Matthew 10:30 (Pym 48, 4676). -/
def v0_302 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Tau, .Rho, .Iota, .Chi, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Alpha, .Iota],
    [.Eta, .Rho, .Iota, .Theta, .Mu, .Eta, .Mu, .Epsilon, .Nu, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v0_302_pair : verseCount .Greek v0_302 = 48 ∧ verseTotal .Greek v0_302 = 4676 := ⟨rfl, rfl⟩

/-- Matthew 10:31 (Pym 42, 5953). -/
def v0_303 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Omicron, .Upsilon, .Nu],
    [.Phi, .Omicron, .Beta, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Sigma, .Tau, .Rho, .Omicron, .Upsilon, .Theta, .Iota, .Omega, .Nu],
    [.Delta, .Iota, .Alpha, .Phi, .Epsilon, .Rho, .Epsilon, .Tau, .Epsilon],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_303_pair : verseCount .Greek v0_303 = 42 ∧ verseTotal .Greek v0_303 = 5953 := ⟨rfl, rfl⟩

/-- Matthew 10:32 (Pym 100, 13853). -/
def v0_304 : VerseOf .Greek := [
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Omega],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_304_pair : verseCount .Greek v0_304 = 100 ∧ verseTotal .Greek v0_304 = 13853 := ⟨rfl, rfl⟩

/-- Matthew 10:33 (Pym 91, 11598). -/
def v0_305 : VerseOf .Greek := [
    [.Omicron, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Delta],
    [.Alpha, .Nu],
    [.Alpha, .Rho, .Nu, .Eta, .Sigma, .Eta, .Tau, .Alpha, .Iota],
    [.Mu, .Epsilon],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Alpha, .Rho, .Nu, .Eta, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_305_pair : verseCount .Greek v0_305 = 91 ∧ verseTotal .Greek v0_305 = 11598 := ⟨rfl, rfl⟩

/-- Matthew 10:34 (Pym 73, 3972). -/
def v0_306 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Nu, .Omicron, .Mu, .Iota, .Sigma, .Eta, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Beta, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Beta, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Mu, .Alpha, .Chi, .Alpha, .Iota, .Rho, .Alpha, .Nu]
  ]
theorem v0_306_pair : verseCount .Greek v0_306 = 73 ∧ verseTotal .Greek v0_306 = 3972 := ⟨rfl, rfl⟩

/-- Matthew 10:35 (Pym 99, 11846). -/
def v0_307 : VerseOf .Greek := [
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Iota, .Chi, .Alpha, .Sigma, .Alpha, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Upsilon, .Gamma, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Mu, .Phi, .Eta, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Epsilon, .Nu, .Theta, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_307_pair : verseCount .Greek v0_307 = 99 ∧ verseTotal .Greek v0_307 = 11846 := ⟨rfl, rfl⟩

/-- Matthew 10:36 (Pym 35, 4567). -/
def v0_308 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Chi, .Theta, .Rho, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Omicron, .Iota],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Kappa, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_308_pair : verseCount .Greek v0_308 = 35 ∧ verseTotal .Greek v0_308 = 4567 := ⟨rfl, rfl⟩

/-- Matthew 10:37 (Pym 87, 10339). -/
def v0_309 : VerseOf .Greek := [
    [.Omicron],
    [.Phi, .Iota, .Lambda, .Omega, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Eta],
    [.Mu, .Eta, .Tau, .Epsilon, .Rho, .Alpha],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Epsilon, .Mu, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Xi, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Phi, .Iota, .Lambda, .Omega, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Eta],
    [.Theta, .Upsilon, .Gamma, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Epsilon, .Mu, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Xi, .Iota, .Omicron, .SigmaFinal]
  ]
theorem v0_309_pair : verseCount .Greek v0_309 = 87 ∧ verseTotal .Greek v0_309 = 10339 := ⟨rfl, rfl⟩

/-- Matthew 10:38 (Pym 66, 7844). -/
def v0_310 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Xi, .Iota, .Omicron, .SigmaFinal]
  ]
theorem v0_310_pair : verseCount .Greek v0_310 = 66 ∧ verseTotal .Greek v0_310 = 7844 := ⟨rfl, rfl⟩

/-- Matthew 10:39 (Pym 79, 11984). -/
def v0_311 : VerseOf .Greek := [
    [.Omicron],
    [.Epsilon, .Upsilon, .Rho, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Rho, .Eta, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v0_311_pair : verseCount .Greek v0_311 = 79 ∧ verseTotal .Greek v0_311 = 11984 := ⟨rfl, rfl⟩

/-- Matthew 10:40 (Pym 64, 6363). -/
def v0_312 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Delta, .Epsilon, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Mu, .Epsilon],
    [.Delta, .Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Nu, .Tau, .Alpha],
    [.Mu, .Epsilon]
  ]
theorem v0_312_pair : verseCount .Greek v0_312 = 64 ∧ verseTotal .Greek v0_312 = 6363 := ⟨rfl, rfl⟩

/-- Matthew 10:41 (Pym 112, 11464). -/
def v0_313 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omicron, .Upsilon],
    [.Mu, .Iota, .Sigma, .Theta, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Eta, .Mu, .Psi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Delta, .Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Mu, .Iota, .Sigma, .Theta, .Omicron, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Lambda, .Eta, .Mu, .Psi, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_313_pair : verseCount .Greek v0_313 = 112 ∧ verseTotal .Greek v0_313 = 11464 := ⟨rfl, rfl⟩

/-- Matthew 10:42 (Pym 102, 13997). -/
def v0_314 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Nu],
    [.Pi, .Omicron, .Tau, .Iota, .Sigma, .Eta],
    [.Epsilon, .Nu, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Mu, .Iota, .Kappa, .Rho, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Psi, .Upsilon, .Chi, .Rho, .Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Eta],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Iota, .Sigma, .Theta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_314_pair : verseCount .Greek v0_314 = 102 ∧ verseTotal .Greek v0_314 = 13997 := ⟨rfl, rfl⟩

/-- Matthew 11:1 (Pym 115, 12246). -/
def v0_315 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Tau, .Alpha, .Sigma, .Sigma, .Omega, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Beta, .Eta],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_315_pair : verseCount .Greek v0_315 = 115 ∧ verseTotal .Greek v0_315 = 12246 := ⟨rfl, rfl⟩

/-- Matthew 11:2 (Pym 71, 12942). -/
def v0_316 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Delta, .Epsilon, .Sigma, .Mu, .Omega, .Tau, .Eta, .Rho, .Iota, .Omega],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_316_pair : verseCount .Greek v0_316 = 71 ∧ verseTotal .Greek v0_316 = 12942 := ⟨rfl, rfl⟩

/-- Matthew 11:3 (Pym 41, 5453). -/
def v0_317 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Sigma, .Upsilon],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Eta],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Omicron, .Kappa, .Omega, .Mu, .Epsilon, .Nu]
  ]
theorem v0_317_pair : verseCount .Greek v0_317 = 41 ∧ verseTotal .Greek v0_317 = 5453 := ⟨rfl, rfl⟩

/-- Matthew 11:4 (Pym 77, 6467). -/
def v0_318 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Tau, .Epsilon],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta],
    [.Alpha],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon]
  ]
theorem v0_318_pair : verseCount .Greek v0_318 = 77 ∧ verseTotal .Greek v0_318 = 6467 := ⟨rfl, rfl⟩

/-- Matthew 11:5 (Pym 115, 12208). -/
def v0_319 : VerseOf .Greek := [
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .Iota],
    [.Alpha, .Nu, .Alpha, .Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Omega, .Lambda, .Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Lambda, .Epsilon, .Pi, .Rho, .Omicron, .Iota],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Omega, .Phi, .Omicron, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Tau, .Omega, .Chi, .Omicron, .Iota],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_319_pair : verseCount .Greek v0_319 = 115 ∧ verseTotal .Greek v0_319 = 12208 := ⟨rfl, rfl⟩

/-- Matthew 11:6 (Pym 40, 2125). -/
def v0_320 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Sigma, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota]
  ]
theorem v0_320_pair : verseCount .Greek v0_320 = 40 ∧ verseTotal .Greek v0_320 = 2125 := ⟨rfl, rfl⟩

/-- Matthew 11:7 (Pym 117, 12594). -/
def v0_321 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Tau, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Rho, .Eta, .Mu, .Omicron, .Nu],
    [.Theta, .Epsilon, .Alpha, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Kappa, .Alpha, .Lambda, .Alpha, .Mu, .Omicron, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Alpha, .Nu, .Epsilon, .Mu, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Lambda, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu]
  ]
theorem v0_321_pair : verseCount .Greek v0_321 = 117 ∧ verseTotal .Greek v0_321 = 12594 := ⟨rfl, rfl⟩

/-- Matthew 11:8 (Pym 99, 9625). -/
def v0_322 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Alpha, .Tau, .Epsilon],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Mu, .Alpha, .Lambda, .Alpha, .Kappa, .Omicron, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Phi, .Iota, .Epsilon, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Omicron, .Iota],
    [.Tau, .Alpha],
    [.Mu, .Alpha, .Lambda, .Alpha, .Kappa, .Alpha],
    [.Phi, .Omicron, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Omega, .Nu],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v0_322_pair : verseCount .Greek v0_322 = 99 ∧ verseTotal .Greek v0_322 = 9625 := ⟨rfl, rfl⟩

/-- Matthew 11:9 (Pym 61, 6133). -/
def v0_323 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Alpha, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .Nu],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Nu, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_323_pair : verseCount .Greek v0_323 = 61 ∧ verseTotal .Greek v0_323 = 6133 := ⟨rfl, rfl⟩

/-- Matthew 11:10 (Pym 104, 13277). -/
def v0_324 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Lambda, .Lambda, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Upsilon],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Kappa, .Epsilon, .Upsilon, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_324_pair : verseCount .Greek v0_324 = 104 ∧ verseTotal .Greek v0_324 = 13277 := ⟨rfl, rfl⟩

/-- Matthew 11:11 (Pym 119, 15758). -/
def v0_325 : VerseOf .Greek := [
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Eta, .Gamma, .Epsilon, .Rho, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Gamma, .Epsilon, .Nu, .Nu, .Eta, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omega, .Nu],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omega, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_325_pair : verseCount .Greek v0_325 = 119 ∧ verseTotal .Greek v0_325 = 15758 := ⟨rfl, rfl⟩

/-- Matthew 11:12 (Pym 92, 12700). -/
def v0_326 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron],
    [.Delta, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Omega, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Iota],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu],
    [.Beta, .Iota, .Alpha, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Iota, .Alpha, .Sigma, .Tau, .Alpha, .Iota],
    [.Alpha, .Rho, .Pi, .Alpha, .Zeta, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v0_326_pair : verseCount .Greek v0_326 = 92 ∧ verseTotal .Greek v0_326 = 12700 := ⟨rfl, rfl⟩

/-- Matthew 11:13 (Pym 50, 6525). -/
def v0_327 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu]
  ]
theorem v0_327_pair : verseCount .Greek v0_327 = 50 ∧ verseTotal .Greek v0_327 = 6525 := ⟨rfl, rfl⟩

/-- Matthew 11:14 (Pym 49, 4430). -/
def v0_328 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Tau, .Epsilon],
    [.Delta, .Epsilon, .Xi, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omega, .Nu],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v0_328_pair : verseCount .Greek v0_328 = 49 ∧ verseTotal .Greek v0_328 = 4430 := ⟨rfl, rfl⟩

/-- Matthew 11:15 (Pym 15, 4222). -/
def v0_329 : VerseOf .Greek := [
    [.Omicron],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Omega, .Tau, .Alpha],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Omega]
  ]
theorem v0_329_pair : verseCount .Greek v0_329 = 15 ∧ verseTotal .Greek v0_329 = 4222 := ⟨rfl, rfl⟩

/-- Matthew 11:16 (Pym 93, 10297). -/
def v0_330 : VerseOf .Greek := [
    [.Tau, .Iota, .Nu, .Iota],
    [.Delta, .Epsilon],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .Sigma, .Omega],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Omicron, .Mu, .Omicron, .Iota, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Phi, .Omega, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_330_pair : verseCount .Greek v0_330 = 93 ∧ verseTotal .Greek v0_330 = 10297 := ⟨rfl, rfl⟩

/-- Matthew 11:17 (Pym 61, 6461). -/
def v0_331 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Eta, .Upsilon, .Lambda, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Omega, .Rho, .Chi, .Eta, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Theta, .Rho, .Eta, .Nu, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Kappa, .Omicron, .Psi, .Alpha, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_331_pair : verseCount .Greek v0_331 = 61 ∧ verseTotal .Greek v0_331 = 6461 := ⟨rfl, rfl⟩

/-- Matthew 11:18 (Pym 58, 5819). -/
def v0_332 : VerseOf .Greek := [
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Sigma, .Theta, .Iota, .Omega, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Pi, .Iota, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omicron, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota]
  ]
theorem v0_332_pair : verseCount .Greek v0_332 = 58 ∧ verseTotal .Greek v0_332 = 5819 := ⟨rfl, rfl⟩

/-- Matthew 11:19 (Pym 133, 19336). -/
def v0_333 : VerseOf .Greek := [
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Theta, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Phi, .Alpha, .Gamma, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota, .Nu, .Omicron, .Pi, .Omicron, .Tau, .Eta, .SigmaFinal],
    [.Tau, .Epsilon, .Lambda, .Omega, .Nu, .Omega, .Nu],
    [.Phi, .Iota, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Theta, .Eta],
    [.Eta],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_333_pair : verseCount .Greek v0_333 = 133 ∧ verseTotal .Greek v0_333 = 19336 := ⟨rfl, rfl⟩

/-- Matthew 11:20 (Pym 80, 7257). -/
def v0_334 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Omicron, .Nu, .Epsilon, .Iota, .Delta, .Iota, .Zeta, .Epsilon, .Iota, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Nu, .Tau, .Omicron],
    [.Alpha, .Iota],
    [.Pi, .Lambda, .Epsilon, .Iota, .Sigma, .Tau, .Alpha, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Nu, .Omicron, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_334_pair : verseCount .Greek v0_334 = 80 ∧ verseTotal .Greek v0_334 = 7257 := ⟨rfl, rfl⟩

/-- Matthew 11:21 (Pym 116, 11007). -/
def v0_335 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Chi, .Omicron, .Rho, .Alpha, .Zeta, .Iota, .Nu],
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Beta, .Eta, .Theta, .Sigma, .Alpha, .Iota, .Delta, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Upsilon, .Rho, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Iota, .Delta, .Omega, .Nu, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Nu, .Tau, .Omicron],
    [.Alpha, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Iota],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Alpha, .Lambda, .Alpha, .Iota],
    [.Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Sigma, .Alpha, .Kappa, .Kappa, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Pi, .Omicron, .Delta, .Omega],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Nu, .Omicron, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_335_pair : verseCount .Greek v0_335 = 116 ∧ verseTotal .Greek v0_335 = 11007 := ⟨rfl, rfl⟩

/-- Matthew 11:22 (Pym 60, 7750). -/
def v0_336 : VerseOf .Greek := [
    [.Pi, .Lambda, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Upsilon, .Rho, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Iota, .Delta, .Omega, .Nu, .Iota],
    [.Alpha, .Nu, .Epsilon, .Kappa, .Tau, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Eta],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_336_pair : verseCount .Greek v0_336 = 60 ∧ verseTotal .Greek v0_336 = 7750 := ⟨rfl, rfl⟩

/-- Matthew 11:23 (Pym 124, 12809). -/
def v0_337 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Kappa, .Alpha, .Phi, .Alpha, .Rho, .Nu, .Alpha, .Omicron, .Upsilon, .Mu],
    [.Mu, .Eta],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Upsilon, .Psi, .Omega, .Theta, .Eta, .Sigma, .Eta],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Delta, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Eta, .Sigma, .Eta],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Sigma, .Omicron, .Delta, .Omicron, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Iota],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Mu, .Epsilon, .Iota, .Nu, .Epsilon, .Nu],
    [.Alpha, .Nu],
    [.Mu, .Epsilon, .Chi, .Rho, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu]
  ]
theorem v0_337_pair : verseCount .Greek v0_337 = 124 ∧ verseTotal .Greek v0_337 = 12809 := ⟨rfl, rfl⟩

/-- Matthew 11:24 (Pym 58, 6450). -/
def v0_338 : VerseOf .Greek := [
    [.Pi, .Lambda, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Gamma, .Eta],
    [.Sigma, .Omicron, .Delta, .Omicron, .Mu, .Omega, .Nu],
    [.Alpha, .Nu, .Epsilon, .Kappa, .Tau, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Eta],
    [.Sigma, .Omicron, .Iota]
  ]
theorem v0_338_pair : verseCount .Greek v0_338 = 58 ∧ verseTotal .Greek v0_338 = 6450 := ⟨rfl, rfl⟩

/-- Matthew 11:25 (Pym 139, 18384). -/
def v0_339 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omega],
    [.Tau, .Omega],
    [.Kappa, .Alpha, .Iota, .Rho, .Omega],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Xi, .Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .Mu, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa, .Rho, .Upsilon, .Psi, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Alpha, .Pi, .Omicron],
    [.Sigma, .Omicron, .Phi, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Alpha, .Lambda, .Upsilon, .Psi, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Nu, .Eta, .Pi, .Iota, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_339_pair : verseCount .Greek v0_339 = 139 ∧ verseTotal .Greek v0_339 = 18384 := ⟨rfl, rfl⟩

/-- Matthew 11:26 (Pym 43, 4947). -/
def v0_340 : VerseOf .Greek := [
    [.Nu, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Iota, .Alpha],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_340_pair : verseCount .Greek v0_340 = 43 ∧ verseTotal .Greek v0_340 = 4947 := ⟨rfl, rfl⟩

/-- Matthew 11:27 (Pym 134, 14568). -/
def v0_341 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Mu, .Omicron, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omega],
    [.Epsilon, .Alpha, .Nu],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Eta, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Psi, .Alpha, .Iota]
  ]
theorem v0_341_pair : verseCount .Greek v0_341 = 134 ∧ verseTotal .Greek v0_341 = 14568 := ⟨rfl, rfl⟩

/-- Matthew 11:28 (Pym 60, 7929). -/
def v0_342 : VerseOf .Greek := [
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Kappa, .Omicron, .Pi, .Iota, .Omega, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Phi, .Omicron, .Rho, .Tau, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Alpha, .Nu, .Alpha, .Pi, .Alpha, .Upsilon, .Sigma, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_342_pair : verseCount .Greek v0_342 = 60 ∧ verseTotal .Greek v0_342 = 7929 := ⟨rfl, rfl⟩

/-- Matthew 11:29 (Pym 102, 11976). -/
def v0_343 : VerseOf .Greek := [
    [.Alpha, .Rho, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Zeta, .Upsilon, .Gamma, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Phi],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Theta, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Pi],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Rho, .Alpha, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Eta, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Nu, .Alpha, .Pi, .Alpha, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Psi, .Upsilon, .Chi, .Alpha, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_343_pair : verseCount .Greek v0_343 = 102 ∧ verseTotal .Greek v0_343 = 11976 := ⟨rfl, rfl⟩

/-- Matthew 11:30 (Pym 46, 6174). -/
def v0_344 : VerseOf .Greek := [
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Zeta, .Upsilon, .Gamma, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Chi, .Rho, .Eta, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Phi, .Omicron, .Rho, .Tau, .Iota, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Alpha, .Phi, .Rho, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_344_pair : verseCount .Greek v0_344 = 46 ∧ verseTotal .Greek v0_344 = 6174 := ⟨rfl, rfl⟩

/-- Matthew 12:1 (Pym 115, 13280). -/
def v0_345 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omega],
    [.Tau, .Omega],
    [.Kappa, .Alpha, .Iota, .Rho, .Omega],
    [.Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Eta],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Sigma, .Iota, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Pi, .Omicron, .Rho, .Iota, .Mu, .Omega, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Nu, .Alpha, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Xi, .Alpha, .Nu, .Tau, .Omicron],
    [.Tau, .Iota, .Lambda, .Lambda, .Epsilon, .Iota, .Nu],
    [.Sigma, .Tau, .Alpha, .Chi, .Upsilon, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Theta, .Iota, .Epsilon, .Iota, .Nu]
  ]
theorem v0_345_pair : verseCount .Greek v0_345 = 115 ∧ verseTotal .Greek v0_345 = 13280 := ⟨rfl, rfl⟩

/-- Matthew 12:2 (Pym 79, 8546). -/
def v0_346 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omega]
  ]
theorem v0_346_pair : verseCount .Greek v0_346 = 79 ∧ verseTotal .Greek v0_346 = 8546 := ⟨rfl, rfl⟩

/-- Matthew 12:3 (Pym 65, 6479). -/
def v0_347 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu, .Epsilon, .Gamma, .Nu, .Omega, .Tau, .Epsilon],
    [.Tau, .Iota],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Nu, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_347_pair : verseCount .Greek v0_347 = 65 ∧ verseTotal .Greek v0_347 = 6479 := ⟨rfl, rfl⟩

/-- Matthew 12:4 (Pym 118, 15495). -/
def v0_348 : VerseOf .Greek := [
    [.Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Theta, .Epsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Phi, .Alpha, .Gamma, .Omicron, .Nu],
    [.Omicron],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Xi, .Omicron, .Nu],
    [.Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Omicron, .Nu, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_348_pair : verseCount .Greek v0_348 = 118 ∧ verseTotal .Greek v0_348 = 15495 := ⟨rfl, rfl⟩

/-- Matthew 12:5 (Pym 87, 10264). -/
def v0_349 : VerseOf .Greek := [
    [.Eta],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu, .Epsilon, .Gamma, .Nu, .Omega, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Nu, .Omicron, .Mu, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Tau, .Omicron],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omicron, .Nu],
    [.Beta, .Epsilon, .Beta, .Eta, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Iota, .Tau, .Iota, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v0_349_pair : verseCount .Greek v0_349 = 87 ∧ verseTotal .Greek v0_349 = 10264 := ⟨rfl, rfl⟩

/-- Matthew 12:6 (Pym 35, 4638). -/
def v0_350 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omega, .Delta, .Epsilon]
  ]
theorem v0_350_pair : verseCount .Greek v0_350 = 35 ∧ verseTotal .Greek v0_350 = 4638 := ⟨rfl, rfl⟩

/-- Matthew 12:7 (Pym 70, 7842). -/
def v0_351 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Nu, .Omega, .Kappa, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Delta, .Iota, .Kappa, .Alpha, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Iota, .Tau, .Iota, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_351_pair : verseCount .Greek v0_351 = 70 ∧ verseTotal .Greek v0_351 = 7842 := ⟨rfl, rfl⟩

/-- Matthew 12:8 (Pym 41, 6245). -/
def v0_352 : VerseOf .Greek := [
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon]
  ]
theorem v0_352_pair : verseCount .Greek v0_352 = 41 ∧ verseTotal .Greek v0_352 = 6245 := ⟨rfl, rfl⟩

/-- Matthew 12:9 (Pym 42, 4425). -/
def v0_353 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_353_pair : verseCount .Greek v0_353 = 42 ∧ verseTotal .Greek v0_353 = 4425 := ⟨rfl, rfl⟩

/-- Matthew 12:10 (Pym 106, 12590). -/
def v0_354 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Xi, .Eta, .Rho, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Sigma, .Iota, .Nu],
    [.Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Rho, .Eta, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_354_pair : verseCount .Greek v0_354 = 106 ∧ verseTotal .Greek v0_354 = 12590 := ⟨rfl, rfl⟩

/-- Matthew 12:11 (Pym 116, 12110). -/
def v0_355 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Iota],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Mu, .Pi, .Epsilon, .Sigma, .Eta],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Beta, .Omicron, .Theta, .Upsilon, .Nu, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Kappa, .Rho, .Alpha, .Tau, .Eta, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Epsilon, .Iota]
  ]
theorem v0_355_pair : verseCount .Greek v0_355 = 116 ∧ verseTotal .Greek v0_355 = 12110 := ⟨rfl, rfl⟩

/-- Matthew 12:12 (Pym 65, 8895). -/
def v0_356 : VerseOf .Greek := [
    [.Pi, .Omicron, .Sigma, .Omega],
    [.Omicron, .Upsilon, .Nu],
    [.Delta, .Iota, .Alpha, .Phi, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Nu]
  ]
theorem v0_356_pair : verseCount .Greek v0_356 = 65 ∧ verseTotal .Greek v0_356 = 8895 := ⟨rfl, rfl⟩

/-- Matthew 12:13 (Pym 76, 9102). -/
def v0_357 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega],
    [.Epsilon, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Tau, .Epsilon, .Iota, .Nu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Tau, .Alpha, .Theta, .Eta],
    [.Upsilon, .Gamma, .Iota, .Eta, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Eta],
    [.Alpha, .Lambda, .Lambda, .Eta]
  ]
theorem v0_357_pair : verseCount .Greek v0_357 = 76 ∧ verseTotal .Greek v0_357 = 9102 := ⟨rfl, rfl⟩

/-- Matthew 12:14 (Pym 66, 8064). -/
def v0_358 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Sigma, .Upsilon, .Mu, .Beta, .Omicron, .Upsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_358_pair : verseCount .Greek v0_358 = 66 ∧ verseTotal .Greek v0_358 = 8064 := ⟨rfl, rfl⟩

/-- Matthew 12:15 (Pym 81, 9195). -/
def v0_359 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Gamma, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Chi, .Omega, .Rho, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v0_359_pair : verseCount .Greek v0_359 = 81 ∧ verseTotal .Greek v0_359 = 9195 := ⟨rfl, rfl⟩

/-- Matthew 12:16 (Pym 45, 4849). -/
def v0_360 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Iota, .Mu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_360_pair : verseCount .Greek v0_360 = 45 ∧ verseTotal .Greek v0_360 = 4849 := ⟨rfl, rfl⟩

/-- Matthew 12:17 (Pym 45, 5368). -/
def v0_361 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Rho, .Eta, .Theta, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Eta, .Sigma, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_361_pair : verseCount .Greek v0_361 = 45 ∧ verseTotal .Greek v0_361 = 5368 := ⟨rfl, rfl⟩

/-- Matthew 12:18 (Pym 106, 11512). -/
def v0_362 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Omicron],
    [.Pi, .Alpha, .Iota, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Nu],
    [.Eta, .Rho, .Epsilon, .Tau, .Iota, .Sigma, .Alpha],
    [.Omicron],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Nu],
    [.Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Eta, .Sigma, .Epsilon, .Nu],
    [.Eta],
    [.Psi, .Upsilon, .Chi, .Eta],
    [.Mu, .Omicron, .Upsilon],
    [.Theta, .Eta, .Sigma, .Omega],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Rho, .Iota, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Epsilon, .Iota]
  ]
theorem v0_362_pair : verseCount .Greek v0_362 = 106 ∧ verseTotal .Greek v0_362 = 11512 := ⟨rfl, rfl⟩

/-- Matthew 12:19 (Pym 64, 7874). -/
def v0_363 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Rho, .Iota, .Sigma, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Kappa, .Rho, .Alpha, .Upsilon, .Gamma, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Lambda, .Alpha, .Tau, .Epsilon, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_363_pair : verseCount .Greek v0_363 = 64 ∧ verseTotal .Greek v0_363 = 7874 := ⟨rfl, rfl⟩

/-- Matthew 12:20 (Pym 84, 7757). -/
def v0_364 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Lambda, .Alpha, .Mu, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Nu, .Tau, .Epsilon, .Tau, .Rho, .Iota, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Alpha, .Xi, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Iota, .Nu, .Omicron, .Nu],
    [.Tau, .Upsilon, .Phi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Sigma, .Beta, .Epsilon, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Nu],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Nu, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Rho, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v0_364_pair : verseCount .Greek v0_364 = 84 ∧ verseTotal .Greek v0_364 = 7757 := ⟨rfl, rfl⟩

/-- Matthew 12:21 (Pym 30, 3770). -/
def v0_365 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Epsilon, .Lambda, .Pi, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_365_pair : verseCount .Greek v0_365 = 30 ∧ verseTotal .Greek v0_365 = 3770 := ⟨rfl, rfl⟩

/-- Matthew 12:22 (Pym 93, 12270). -/
def v0_366 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Nu, .Epsilon, .Chi, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Omega, .Phi, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omega, .Phi, .Omicron, .Nu],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Iota, .Nu]
  ]
theorem v0_366_pair : verseCount .Greek v0_366 = 93 ∧ verseTotal .Greek v0_366 = 12270 := ⟨rfl, rfl⟩

/-- Matthew 12:23 (Pym 58, 5849). -/
def v0_367 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Iota, .Sigma, .Tau, .Alpha, .Nu, .Tau, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Mu, .Eta, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta]
  ]
theorem v0_367_pair : verseCount .Greek v0_367 = 58 ∧ verseTotal .Greek v0_367 = 5849 := ⟨rfl, rfl⟩

/-- Matthew 12:24 (Pym 91, 9663). -/
def v0_368 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Tau, .Alpha],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Beta, .Epsilon, .Epsilon, .Lambda, .Zeta, .Epsilon, .Beta, .Omicron, .Upsilon, .Lambda],
    [.Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Iota],
    [.Tau, .Omega, .Nu],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omega, .Nu]
  ]
theorem v0_368_pair : verseCount .Greek v0_368 = 91 ∧ verseTotal .Greek v0_368 = 9663 := ⟨rfl, rfl⟩

/-- Matthew 12:25 (Pym 125, 11987). -/
def v0_369 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Delta, .Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Theta, .Upsilon, .Mu, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Mu, .Epsilon, .Rho, .Iota, .Sigma, .Theta, .Epsilon, .Iota, .Sigma, .Alpha],
    [.Kappa, .Alpha, .Theta],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Rho, .Eta, .Mu, .Omicron, .Upsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Pi, .Omicron, .Lambda, .Iota, .SigmaFinal],
    [.Eta],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Mu, .Epsilon, .Rho, .Iota, .Sigma, .Theta, .Epsilon, .Iota, .Sigma, .Alpha],
    [.Kappa, .Alpha, .Theta],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Sigma, .Tau, .Alpha, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_369_pair : verseCount .Greek v0_369 = 125 ∧ verseTotal .Greek v0_369 = 11987 := ⟨rfl, rfl⟩

/-- Matthew 12:26 (Pym 77, 7775). -/
def v0_370 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha, .Nu],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Epsilon, .Phi],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Mu, .Epsilon, .Rho, .Iota, .Sigma, .Theta, .Eta],
    [.Pi, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Sigma, .Tau, .Alpha, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_370_pair : verseCount .Greek v0_370 = 77 ∧ verseTotal .Greek v0_370 = 7775 := ⟨rfl, rfl⟩

/-- Matthew 12:27 (Pym 94, 10246). -/
def v0_371 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Nu],
    [.Beta, .Epsilon, .Epsilon, .Lambda, .Zeta, .Epsilon, .Beta, .Omicron, .Upsilon, .Lambda],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Omega],
    [.Tau, .Alpha],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha],
    [.Omicron, .Iota],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Iota, .Nu, .Iota],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Kappa, .Rho, .Iota, .Tau, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_371_pair : verseCount .Greek v0_371 = 94 ∧ verseTotal .Greek v0_371 = 10246 := ⟨rfl, rfl⟩

/-- Matthew 12:28 (Pym 70, 7171). -/
def v0_372 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Omega],
    [.Tau, .Alpha],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha],
    [.Alpha, .Rho, .Alpha],
    [.Epsilon, .Phi, .Theta, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Phi],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_372_pair : verseCount .Greek v0_372 = 70 ∧ verseTotal .Greek v0_372 = 7171 := ⟨rfl, rfl⟩

/-- Matthew 12:29 (Pym 122, 14882). -/
def v0_373 : VerseOf .Greek := [
    [.Eta],
    [.Pi, .Omega, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Sigma, .Chi, .Upsilon, .Rho, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Sigma, .Kappa, .Epsilon, .Upsilon, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Pi, .Alpha, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Delta, .Eta, .Sigma, .Eta],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Sigma, .Chi, .Upsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha, .Rho, .Pi, .Alpha, .Sigma, .Epsilon, .Iota]
  ]
theorem v0_373_pair : verseCount .Greek v0_373 = 122 ∧ verseTotal .Greek v0_373 = 14882 := ⟨rfl, rfl⟩

/-- Matthew 12:30 (Pym 53, 6244). -/
def v0_374 : VerseOf .Greek := [
    [.Omicron],
    [.Mu, .Eta],
    [.Omega, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Mu, .Eta],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Sigma, .Kappa, .Omicron, .Rho, .Pi, .Iota, .Zeta, .Epsilon, .Iota]
  ]
theorem v0_374_pair : verseCount .Greek v0_374 = 53 ∧ verseTotal .Greek v0_374 = 6244 := ⟨rfl, rfl⟩

/-- Matthew 12:31 (Pym 99, 11244). -/
def v0_375 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Iota, .Alpha],
    [.Alpha, .Phi, .Epsilon, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Eta],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Iota, .Alpha],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Phi, .Epsilon, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_375_pair : verseCount .Greek v0_375 = 99 ∧ verseTotal .Greek v0_375 = 11244 := ⟨rfl, rfl⟩

/-- Matthew 12:32 (Pym 137, 21561). -/
def v0_376 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Iota, .Pi, .Eta],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Alpha, .Phi, .Epsilon, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .SigmaFinal],
    [.Delta],
    [.Alpha, .Nu],
    [.Epsilon, .Iota, .Pi, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Phi, .Epsilon, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Tau, .Omega],
    [.Alpha, .Iota, .Omega, .Nu, .Iota],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Iota]
  ]
theorem v0_376_pair : verseCount .Greek v0_376 = 137 ∧ verseTotal .Greek v0_376 = 21561 := ⟨rfl, rfl⟩

/-- Matthew 12:33 (Pym 125, 11522). -/
def v0_377 : VerseOf .Greek := [
    [.Eta],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Delta, .Epsilon, .Nu, .Delta, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Eta],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Delta, .Epsilon, .Nu, .Delta, .Rho, .Omicron, .Nu],
    [.Sigma, .Alpha, .Pi, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Pi, .Rho, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Delta, .Epsilon, .Nu, .Delta, .Rho, .Omicron, .Nu],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_377_pair : verseCount .Greek v0_377 = 125 ∧ verseTotal .Greek v0_377 = 11522 := ⟨rfl, rfl⟩

/-- Matthew 12:34 (Pym 92, 9291). -/
def v0_378 : VerseOf .Greek := [
    [.Gamma, .Epsilon, .Nu, .Nu, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Chi, .Iota, .Delta, .Nu, .Omega, .Nu],
    [.Pi, .Omega, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Gamma, .Alpha, .Theta, .Alpha],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Iota],
    [.Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota]
  ]
theorem v0_378_pair : verseCount .Greek v0_378 = 92 ∧ verseTotal .Greek v0_378 = 9291 := ⟨rfl, rfl⟩

/-- Matthew 12:35 (Pym 100, 9411). -/
def v0_379 : VerseOf .Greek := [
    [.Omicron],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Upsilon],
    [.Theta, .Eta, .Sigma, .Alpha, .Upsilon, .Rho, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Alpha, .Gamma, .Alpha, .Theta, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Upsilon],
    [.Theta, .Eta, .Sigma, .Alpha, .Upsilon, .Rho, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Alpha]
  ]
theorem v0_379_pair : verseCount .Greek v0_379 = 100 ∧ verseTotal .Greek v0_379 = 9411 := ⟨rfl, rfl⟩

/-- Matthew 12:36 (Pym 85, 9518). -/
def v0_380 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Rho, .Eta, .Mu, .Alpha],
    [.Alpha, .Rho, .Gamma, .Omicron, .Nu],
    [.Omicron],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota],
    [.Alpha, .Pi, .Omicron, .Delta, .Omega, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_380_pair : verseCount .Greek v0_380 = 85 ∧ verseTotal .Greek v0_380 = 9518 := ⟨rfl, rfl⟩

/-- Matthew 12:37 (Pym 55, 7583). -/
def v0_381 : VerseOf .Greek := [
    [.Epsilon, .Kappa],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omega, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omega, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Theta, .Eta, .Sigma, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omega, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Delta, .Iota, .Kappa, .Alpha, .Sigma, .Theta, .Eta, .Sigma, .Eta]
  ]
theorem v0_381_pair : verseCount .Greek v0_381 = 55 ∧ verseTotal .Greek v0_381 = 7583 := ⟨rfl, rfl⟩

/-- Matthew 12:38 (Pym 91, 9848). -/
def v0_382 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon],
    [.Theta, .Epsilon, .Lambda, .Omicron, .Mu, .Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Sigma, .Omicron, .Upsilon],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu]
  ]
theorem v0_382_pair : verseCount .Greek v0_382 = 91 ∧ verseTotal .Greek v0_382 = 9848 := ⟨rfl, rfl⟩

/-- Matthew 12:39 (Pym 114, 10063). -/
def v0_383 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Omicron, .Iota, .Chi, .Alpha, .Lambda, .Iota, .SigmaFinal],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Zeta, .Eta, .Tau, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Delta, .Omicron, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Tau, .Omicron],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Iota, .Omega, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_383_pair : verseCount .Greek v0_383 = 114 ∧ verseTotal .Greek v0_383 = 10063 := ⟨rfl, rfl⟩

/-- Matthew 12:40 (Pym 126, 16386). -/
def v0_384 : VerseOf .Greek := [
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Gamma, .Alpha, .Rho],
    [.Eta, .Nu],
    [.Iota, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Omicron, .Iota, .Lambda, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Eta, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Nu, .Upsilon, .Kappa, .Tau, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Nu, .Upsilon, .Kappa, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v0_384_pair : verseCount .Greek v0_384 = 126 ∧ verseTotal .Greek v0_384 = 16386 := ⟨rfl, rfl⟩

/-- Matthew 12:41 (Pym 126, 13001). -/
def v0_385 : VerseOf .Greek := [
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Nu, .Iota, .Nu, .Epsilon, .Upsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Nu, .Omicron, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Kappa, .Eta, .Rho, .Upsilon, .Gamma, .Mu, .Alpha],
    [.Iota, .Omega, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu],
    [.Iota, .Omega, .Nu, .Alpha],
    [.Omega, .Delta, .Epsilon]
  ]
theorem v0_385_pair : verseCount .Greek v0_385 = 126 ∧ verseTotal .Greek v0_385 = 13001 := ⟨rfl, rfl⟩

/-- Matthew 12:42 (Pym 148, 16764). -/
def v0_386 : VerseOf .Greek := [
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Iota, .Sigma, .Sigma, .Alpha],
    [.Nu, .Omicron, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Pi, .Epsilon, .Rho, .Alpha, .Tau, .Omega, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha, .Nu],
    [.Sigma, .Omicron, .Lambda, .Omicron, .Mu, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu],
    [.Sigma, .Omicron, .Lambda, .Omicron, .Mu, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Omega, .Delta, .Epsilon]
  ]
theorem v0_386_pair : verseCount .Greek v0_386 = 148 ∧ verseTotal .Greek v0_386 = 16764 := ⟨rfl, rfl⟩

/-- Matthew 12:43 (Pym 95, 11709). -/
def v0_387 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Eta],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Delta, .Iota, .Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Delta, .Iota],
    [.Alpha, .Nu, .Upsilon, .Delta, .Rho, .Omega, .Nu],
    [.Tau, .Omicron, .Pi, .Omega, .Nu],
    [.Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Nu, .Alpha, .Pi, .Alpha, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Chi],
    [.Epsilon, .Upsilon, .Rho, .Iota, .Sigma, .Kappa, .Epsilon, .Iota]
  ]
theorem v0_387_pair : verseCount .Greek v0_387 = 95 ∧ verseTotal .Greek v0_387 = 11709 := ⟨rfl, rfl⟩

/-- Matthew 12:44 (Pym 95, 9063). -/
def v0_388 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Omega],
    [.Omicron, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Rho, .Iota, .Sigma, .Kappa, .Epsilon, .Iota],
    [.Sigma, .Chi, .Omicron, .Lambda, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Alpha],
    [.Sigma, .Epsilon, .Sigma, .Alpha, .Rho, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Epsilon, .Kappa, .Omicron, .Sigma, .Mu, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Nu]
  ]
theorem v0_388_pair : verseCount .Greek v0_388 = 95 ∧ verseTotal .Greek v0_388 = 9063 := ⟨rfl, rfl⟩

/-- Matthew 12:45 (Pym 180, 21138). -/
def v0_389 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota],
    [.Mu, .Epsilon, .Theta],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Alpha],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Tau, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Upsilon],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .Nu, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Eta],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Alpha]
  ]
theorem v0_389_pair : verseCount .Greek v0_389 = 180 ∧ verseTotal .Greek v0_389 = 21138 := ⟨rfl, rfl⟩

/-- Matthew 12:46 (Pym 90, 11851). -/
def v0_390 : VerseOf .Greek := [
    [.Epsilon, .Tau, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Eta],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Xi, .Omega],
    [.Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Iota]
  ]
theorem v0_390_pair : verseCount .Greek v0_390 = 90 ∧ verseTotal .Greek v0_390 = 11851 := ⟨rfl, rfl⟩

/-- Matthew 12:47 (Pym 73, 8748). -/
def v0_391 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Eta],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Omega],
    [.Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Alpha, .Sigma, .Iota, .Nu],
    [.Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Omicron, .Iota],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Iota]
  ]
theorem v0_391_pair : verseCount .Greek v0_391 = 73 ∧ verseTotal .Greek v0_391 = 8748 := ⟨rfl, rfl⟩

/-- Matthew 12:48 (Pym 73, 7933). -/
def v0_392 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_392_pair : verseCount .Greek v0_392 = 73 ∧ verseTotal .Greek v0_392 = 7933 := ⟨rfl, rfl⟩

/-- Matthew 12:49 (Pym 76, 8511). -/
def v0_393 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Eta],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_393_pair : verseCount .Greek v0_393 = 76 ∧ verseTotal .Greek v0_393 = 8511 := ⟨rfl, rfl⟩

/-- Matthew 12:50 (Pym 86, 9453). -/
def v0_394 : VerseOf .Greek := [
    [.Omicron, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Eta],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_394_pair : verseCount .Greek v0_394 = 86 ∧ verseTotal .Greek v0_394 = 9453 := ⟨rfl, rfl⟩

/-- Matthew 13:1 (Pym 60, 4796). -/
def v0_395 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Eta, .Tau, .Omicron],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu]
  ]
theorem v0_395_pair : verseCount .Greek v0_395 = 60 ∧ verseTotal .Greek v0_395 = 4796 := ⟨rfl, rfl⟩

/-- Matthew 13:2 (Pym 100, 9806). -/
def v0_396 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Eta, .Chi, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu],
    [.Epsilon, .Mu, .Beta, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Theta, .Eta, .Sigma, .Theta, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Gamma, .Iota, .Alpha, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Iota, .Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Iota]
  ]
theorem v0_396_pair : verseCount .Greek v0_396 = 100 ∧ verseTotal .Greek v0_396 = 9806 := ⟨rfl, rfl⟩

/-- Matthew 13:3 (Pym 69, 6186). -/
def v0_397 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Epsilon, .Iota, .Nu]
  ]
theorem v0_397_pair : verseCount .Greek v0_397 = 69 ∧ verseTotal .Greek v0_397 = 6186 := ⟨rfl, rfl⟩

/-- Matthew 13:4 (Pym 73, 6477). -/
def v0_398 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Tau, .Epsilon, .Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Phi, .Alpha, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Alpha]
  ]
theorem v0_398_pair : verseCount .Greek v0_398 = 73 ∧ verseTotal .Greek v0_398 = 6477 := ⟨rfl, rfl⟩

/-- Matthew 13:5 (Pym 85, 7785). -/
def v0_399 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Tau, .Rho, .Omega, .Delta, .Eta],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Chi, .Epsilon, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Xi, .Alpha, .Nu, .Epsilon, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Beta, .Alpha, .Theta, .Omicron, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_399_pair : verseCount .Greek v0_399 = 85 ∧ verseTotal .Greek v0_399 = 7785 := ⟨rfl, rfl⟩
