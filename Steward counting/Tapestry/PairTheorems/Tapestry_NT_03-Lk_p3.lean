/-!
# The Tapestry — NT 03-Lk, part 3 of 3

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


/-- Luke 18:7 (Pym 95, 13433). -/
def v2_0 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Eta],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Kappa, .Delta, .Iota, .Kappa, .Eta, .Sigma, .Iota, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Kappa, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omega, .Nu],
    [.Beta, .Omicron, .Omega, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Epsilon, .Iota],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v2_0_pair : verseCount .Greek v2_0 = 95 ∧ verseTotal .Greek v2_0 = 13433 := ⟨rfl, rfl⟩

/-- Luke 18:8 (Pym 95, 12052). -/
def v2_1 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Iota],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Kappa, .Delta, .Iota, .Kappa, .Eta, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Chi, .Epsilon, .Iota],
    [.Pi, .Lambda, .Eta, .Nu],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Alpha, .Rho, .Alpha],
    [.Epsilon, .Upsilon, .Rho, .Eta, .Sigma, .Epsilon, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v2_1_pair : verseCount .Greek v2_1 = 95 ∧ verseTotal .Greek v2_1 = 12052 := ⟨rfl, rfl⟩

/-- Luke 18:9 (Pym 102, 10507). -/
def v2_2 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Theta, .Omicron, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Phi],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Theta, .Epsilon, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v2_2_pair : verseCount .Greek v2_2 = 102 ∧ verseTotal .Greek v2_2 = 10507 := ⟨rfl, rfl⟩

/-- Luke 18:10 (Pym 71, 7418). -/
def v2_3 : VerseOf .Greek := [
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota],
    [.Delta, .Upsilon, .Omicron],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Iota, .Epsilon, .Rho, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Xi, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Epsilon, .Lambda, .Omega, .Nu, .Eta, .SigmaFinal]
  ]
theorem v2_3_pair : verseCount .Greek v2_3 = 71 ∧ verseTotal .Greek v2_3 = 7418 := ⟨rfl, rfl⟩

/-- Luke 18:11 (Pym 131, 19405). -/
def v2_4 : VerseOf .Greek := [
    [.Omicron],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Sigma, .Tau, .Alpha, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Upsilon, .Chi, .Epsilon, .Tau, .Omicron],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Omicron, .Iota],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Iota],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Alpha, .Rho, .Pi, .Alpha, .Gamma, .Epsilon, .SigmaFinal],
    [.Alpha, .Delta, .Iota, .Kappa, .Omicron, .Iota],
    [.Mu, .Omicron, .Iota, .Chi, .Omicron, .Iota],
    [.Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Tau, .Epsilon, .Lambda, .Omega, .Nu, .Eta, .SigmaFinal]
  ]
theorem v2_4_pair : verseCount .Greek v2_4 = 131 ∧ verseTotal .Greek v2_4 = 19405 := ⟨rfl, rfl⟩

/-- Luke 18:12 (Pym 44, 6878). -/
def v2_5 : VerseOf .Greek := [
    [.Nu, .Eta, .Sigma, .Tau, .Epsilon, .Upsilon, .Omega],
    [.Delta, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Delta, .Epsilon, .Kappa, .Alpha, .Tau, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Omicron, .Sigma, .Alpha],
    [.Kappa, .Tau, .Omega, .Mu, .Alpha, .Iota]
  ]
theorem v2_5_pair : verseCount .Greek v2_5 = 44 ∧ verseTotal .Greek v2_5 = 6878 := ⟨rfl, rfl⟩

/-- Luke 18:13 (Pym 121, 16792). -/
def v2_6 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Tau, .Epsilon, .Lambda, .Omega, .Nu, .Eta, .SigmaFinal],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Theta, .Epsilon, .Lambda, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Rho, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Tau, .Upsilon, .Pi, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Sigma, .Tau, .Eta, .Theta, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Iota, .Lambda, .Alpha, .Sigma, .Theta, .Eta, .Tau, .Iota],
    [.Mu, .Omicron, .Iota],
    [.Tau, .Omega],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omega]
  ]
theorem v2_6_pair : verseCount .Greek v2_6 = 121 ∧ verseTotal .Greek v2_6 = 16792 := ⟨rfl, rfl⟩

/-- Luke 18:14 (Pym 116, 16270). -/
def v2_7 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Beta, .Eta],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon, .Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Upsilon, .Psi, .Omega, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omega, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omega, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Upsilon, .Psi, .Omega, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v2_7_pair : verseCount .Greek v2_7 = 116 ∧ verseTotal .Greek v2_7 = 16270 := ⟨rfl, rfl⟩

/-- Luke 18:15 (Pym 73, 9317). -/
def v2_8 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Phi, .Epsilon, .Rho, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Beta, .Rho, .Epsilon, .Phi, .Eta],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Tau, .Eta, .Tau, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Iota, .Mu, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v2_8_pair : verseCount .Greek v2_8 = 73 ∧ verseTotal .Greek v2_8 = 9317 := ⟨rfl, rfl⟩

/-- Luke 18:16 (Pym 109, 13963). -/
def v2_9 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Alpha, .Phi, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Alpha],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Kappa, .Omega, .Lambda, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v2_9_pair : verseCount .Greek v2_9 = 109 ∧ verseTotal .Greek v2_9 = 13963 := ⟨rfl, rfl⟩

/-- Luke 18:17 (Pym 72, 7099). -/
def v2_10 : VerseOf .Greek := [
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Nu],
    [.Mu, .Eta],
    [.Delta, .Epsilon, .Xi, .Eta, .Tau, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v2_10_pair : verseCount .Greek v2_10 = 72 ∧ verseTotal .Greek v2_10 = 7099 := ⟨rfl, rfl⟩

/-- Luke 18:18 (Pym 76, 9782). -/
def v2_11 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Chi, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon],
    [.Alpha, .Gamma, .Alpha, .Theta, .Epsilon],
    [.Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Eta, .Sigma, .Omega]
  ]
theorem v2_11_pair : verseCount .Greek v2_11 = 76 ∧ verseTotal .Greek v2_11 = 9782 := ⟨rfl, rfl⟩

/-- Luke 18:19 (Pym 58, 4965). -/
def v2_12 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Iota],
    [.Mu, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal]
  ]
theorem v2_12_pair : verseCount .Greek v2_12 = 58 ∧ verseTotal .Greek v2_12 = 4965 := ⟨rfl, rfl⟩

/-- Luke 18:20 (Pym 89, 10870). -/
def v2_13 : VerseOf .Greek := [
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Alpha, .SigmaFinal],
    [.Omicron, .Iota, .Delta, .Alpha, .SigmaFinal],
    [.Mu, .Eta],
    [.Mu, .Omicron, .Iota, .Chi, .Epsilon, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Mu, .Eta],
    [.Phi, .Omicron, .Nu, .Epsilon, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Mu, .Eta],
    [.Kappa, .Lambda, .Epsilon, .Psi, .Eta, .SigmaFinal],
    [.Mu, .Eta],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Sigma, .Eta, .SigmaFinal],
    [.Tau, .Iota, .Mu, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon, .Rho, .Alpha]
  ]
theorem v2_13_pair : verseCount .Greek v2_13 = 89 ∧ verseTotal .Greek v2_13 = 10870 := ⟨rfl, rfl⟩

/-- Luke 18:21 (Pym 38, 4198). -/
def v2_14 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Phi, .Upsilon, .Lambda, .Alpha, .Xi, .Alpha],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Omicron, .Tau, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v2_14_pair : verseCount .Greek v2_14 = 38 ∧ verseTotal .Greek v2_14 = 4198 := ⟨rfl, rfl⟩

/-- Luke 18:22 (Pym 121, 12891). -/
def v2_15 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Lambda, .Epsilon, .Iota, .Pi, .Epsilon, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Omicron, .Sigma, .Alpha],
    [.Epsilon, .Chi, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omega, .Lambda, .Eta, .Sigma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha, .Delta, .Omicron, .SigmaFinal],
    [.Pi, .Tau, .Omega, .Chi, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Eta, .Sigma, .Alpha, .Upsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Upsilon, .Rho, .Omicron],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Mu, .Omicron, .Iota]
  ]
theorem v2_15_pair : verseCount .Greek v2_15 = 121 ∧ verseTotal .Greek v2_15 = 12891 := ⟨rfl, rfl⟩

/-- Luke 18:23 (Pym 50, 5133). -/
def v2_16 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota, .Lambda, .Upsilon, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta],
    [.Eta, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .SigmaFinal],
    [.Sigma, .Phi, .Omicron, .Delta, .Rho, .Alpha]
  ]
theorem v2_16_pair : verseCount .Greek v2_16 = 50 ∧ verseTotal .Greek v2_16 = 5133 := ⟨rfl, rfl⟩

/-- Luke 18:24 (Pym 87, 11704). -/
def v2_17 : VerseOf .Greek := [
    [.Iota, .Delta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Omega, .SigmaFinal],
    [.Delta, .Upsilon, .Sigma, .Kappa, .Omicron, .Lambda, .Omega, .SigmaFinal],
    [.Omicron, .Iota],
    [.Tau, .Alpha],
    [.Chi, .Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Sigma, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v2_17_pair : verseCount .Greek v2_17 = 87 ∧ verseTotal .Greek v2_17 = 11704 := ⟨rfl, rfl⟩

/-- Luke 18:25 (Pym 93, 7889). -/
def v2_18 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Kappa, .Omicron, .Pi, .Omega, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Mu, .Eta, .Lambda, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Rho, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Beta, .Epsilon, .Lambda, .Omicron, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Eta],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu]
  ]
theorem v2_18_pair : verseCount .Greek v2_18 = 93 ∧ verseTotal .Greek v2_18 = 7889 := ⟨rfl, rfl⟩

/-- Luke 18:26 (Pym 39, 3867). -/
def v2_19 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Sigma, .Omega, .Theta, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v2_19_pair : verseCount .Greek v2_19 = 39 ∧ verseTotal .Greek v2_19 = 3867 := ⟨rfl, rfl⟩

/-- Luke 18:27 (Pym 50, 6206). -/
def v2_20 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Alpha],
    [.Alpha, .Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v2_20_pair : verseCount .Greek v2_20 = 50 ∧ verseTotal .Greek v2_20 = 6206 := ⟨rfl, rfl⟩

/-- Luke 18:28 (Pym 52, 4309). -/
def v2_21 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Phi, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha],
    [.Iota, .Delta, .Iota, .Alpha],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Sigma, .Omicron, .Iota]
  ]
theorem v2_21_pair : verseCount .Greek v2_21 = 52 ∧ verseTotal .Greek v2_21 = 4309 := ⟨rfl, rfl⟩

/-- Luke 18:29 (Pym 109, 10093). -/
def v2_22 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Phi, .Eta, .Kappa, .Epsilon, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Eta],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta],
    [.Gamma, .Omicron, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Eta],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Epsilon, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v2_22_pair : verseCount .Greek v2_22 = 109 ∧ verseTotal .Greek v2_22 = 10093 := ⟨rfl, rfl⟩

/-- Luke 18:30 (Pym 75, 12882). -/
def v2_23 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Mu, .Eta],
    [.Alpha, .Pi, .Omicron, .Lambda, .Alpha, .Beta, .Eta],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .Pi, .Lambda, .Alpha, .Sigma, .Iota, .Omicron, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Alpha, .Iota, .Rho, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Iota, .Omega, .Nu, .Iota],
    [.Tau, .Omega],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omega],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu]
  ]
theorem v2_23_pair : verseCount .Greek v2_23 = 75 ∧ verseTotal .Greek v2_23 = 12882 := ⟨rfl, rfl⟩

/-- Luke 18:31 (Pym 126, 16440). -/
def v2_24 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu],
    [.Tau, .Omega],
    [.Upsilon, .Iota, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon]
  ]
theorem v2_24_pair : verseCount .Greek v2_24 = 126 ∧ verseTotal .Greek v2_24 = 16440 := ⟨rfl, rfl⟩

/-- Luke 18:32 (Pym 74, 5967). -/
def v2_25 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Pi, .Alpha, .Iota, .Chi, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Beta, .Rho, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Pi, .Tau, .Upsilon, .Sigma, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v2_25_pair : verseCount .Greek v2_25 = 74 ∧ verseTotal .Greek v2_25 = 5967 := ⟨rfl, rfl⟩

/-- Luke 18:33 (Pym 61, 6813). -/
def v2_26 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Sigma, .Tau, .Iota, .Gamma, .Omega, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Tau, .Eta],
    [.Tau, .Rho, .Iota, .Tau, .Eta],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v2_26_pair : verseCount .Greek v2_26 = 61 ∧ verseTotal .Greek v2_26 = 6813 := ⟨rfl, rfl⟩

/-- Luke 18:34 (Pym 85, 10404). -/
def v2_27 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Sigma, .Upsilon, .Nu, .Eta, .Kappa, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Tau, .Omicron],
    [.Rho, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Epsilon, .Kappa, .Rho, .Upsilon, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omicron, .Nu],
    [.Tau, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Alpha]
  ]
theorem v2_27_pair : verseCount .Greek v2_27 = 85 ∧ verseTotal .Greek v2_27 = 10404 := ⟨rfl, rfl⟩

/-- Luke 18:35 (Pym 69, 8659). -/
def v2_28 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Gamma, .Gamma, .Iota, .Zeta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Iota, .Chi, .Omega],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Eta, .Tau, .Omicron],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Epsilon, .Pi, .Alpha, .Iota, .Tau, .Omega, .Nu]
  ]
theorem v2_28_pair : verseCount .Greek v2_28 = 69 ∧ verseTotal .Greek v2_28 = 8659 := ⟨rfl, rfl⟩

/-- Luke 18:36 (Pym 48, 5819). -/
def v2_29 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Upsilon, .Nu, .Theta, .Alpha, .Nu, .Epsilon, .Tau, .Omicron],
    [.Tau, .Iota],
    [.Epsilon, .Iota, .Eta],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron]
  ]
theorem v2_29_pair : verseCount .Greek v2_29 = 48 ∧ verseTotal .Greek v2_29 = 5819 := ⟨rfl, rfl⟩

/-- Luke 18:37 (Pym 45, 5480). -/
def v2_30 : VerseOf .Greek := [
    [.Alpha, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Nu, .Alpha, .Zeta, .Omega, .Rho, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v2_30_pair : verseCount .Greek v2_30 = 45 ∧ verseTotal .Greek v2_30 = 5480 := ⟨rfl, rfl⟩

/-- Luke 18:38 (Pym 37, 3194). -/
def v2_31 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Omicron, .Eta, .Sigma, .Epsilon, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Epsilon],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Sigma, .Omicron, .Nu],
    [.Mu, .Epsilon]
  ]
theorem v2_31_pair : verseCount .Greek v2_31 = 37 ∧ verseTotal .Greek v2_31 = 3194 := ⟨rfl, rfl⟩

/-- Luke 18:39 (Pym 78, 7917). -/
def v2_32 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Alpha, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Iota, .Mu, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Sigma, .Iota, .Gamma, .Eta, .Sigma, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Zeta, .Epsilon, .Nu],
    [.Upsilon, .Iota, .Epsilon],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Sigma, .Omicron, .Nu],
    [.Mu, .Epsilon]
  ]
theorem v2_32_pair : verseCount .Greek v2_32 = 78 ∧ verseTotal .Greek v2_32 = 7917 := ⟨rfl, rfl⟩

/-- Luke 18:40 (Pym 78, 9582). -/
def v2_33 : VerseOf .Greek := [
    [.Sigma, .Tau, .Alpha, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Chi, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Gamma, .Gamma, .Iota, .Sigma, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v2_33_pair : verseCount .Greek v2_33 = 78 ∧ verseTotal .Greek v2_33 = 9582 := ⟨rfl, rfl⟩

/-- Luke 18:41 (Pym 41, 4431). -/
def v2_34 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Nu, .Alpha, .Beta, .Lambda, .Epsilon, .Psi, .Omega]
  ]
theorem v2_34_pair : verseCount .Greek v2_34 = 41 ∧ verseTotal .Greek v2_34 = 4431 := ⟨rfl, rfl⟩

/-- Luke 18:42 (Pym 47, 6512). -/
def v2_35 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Nu, .Alpha, .Beta, .Lambda, .Epsilon, .Psi, .Omicron, .Nu],
    [.Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Sigma, .Epsilon, .Sigma, .Omega, .Kappa, .Epsilon, .Nu],
    [.Sigma, .Epsilon]
  ]
theorem v2_35_pair : verseCount .Greek v2_35 = 47 ∧ verseTotal .Greek v2_35 = 6512 := ⟨rfl, rfl⟩

/-- Luke 18:43 (Pym 82, 10036). -/
def v2_36 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Chi, .Rho, .Eta, .Mu, .Alpha],
    [.Alpha, .Nu, .Epsilon, .Beta, .Lambda, .Epsilon, .Psi, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Omicron, .Xi, .Alpha, .Zeta, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Lambda, .Alpha, .Omicron, .SigmaFinal],
    [.Iota, .Delta, .Omega, .Nu],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Iota, .Nu, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v2_36_pair : verseCount .Greek v2_36 = 82 ∧ verseTotal .Greek v2_36 = 10036 := ⟨rfl, rfl⟩

/-- Luke 19:1 (Pym 28, 4120). -/
def v2_37 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Delta, .Iota, .Eta, .Rho, .Chi, .Epsilon, .Tau, .Omicron],
    [.Tau, .Eta, .Nu],
    [.Iota, .Epsilon, .Rho, .Iota, .Chi, .Omega]
  ]
theorem v2_37_pair : verseCount .Greek v2_37 = 28 ∧ verseTotal .Greek v2_37 = 4120 := ⟨rfl, rfl⟩

/-- Luke 19:2 (Pym 73, 8236). -/
def v2_38 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Zeta, .Alpha, .Kappa, .Chi, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Alpha, .Rho, .Chi, .Iota, .Tau, .Epsilon, .Lambda, .Omega, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .SigmaFinal]
  ]
theorem v2_38_pair : verseCount .Greek v2_38 = 73 ∧ verseTotal .Greek v2_38 = 8236 := ⟨rfl, rfl⟩

/-- Luke 19:3 (Pym 74, 7388). -/
def v2_39 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Zeta, .Eta, .Tau, .Epsilon, .Iota],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Eta],
    [.Eta, .Lambda, .Iota, .Kappa, .Iota, .Alpha],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Nu]
  ]
theorem v2_39_pair : verseCount .Greek v2_39 = 74 ∧ verseTotal .Greek v2_39 = 7388 := ⟨rfl, rfl⟩

/-- Luke 19:4 (Pym 82, 6231). -/
def v2_40 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Delta, .Rho, .Alpha, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta],
    [.Epsilon, .Pi, .Iota],
    [.Sigma, .Upsilon, .Kappa, .Omicron, .Mu, .Omicron, .Rho, .Epsilon, .Alpha, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Iota, .Delta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Nu],
    [.Delta, .Iota, .Epsilon, .Rho, .Chi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v2_40_pair : verseCount .Greek v2_40 = 82 ∧ verseTotal .Greek v2_40 = 6231 := ⟨rfl, rfl⟩

/-- Luke 19:5 (Pym 105, 11150). -/
def v2_41 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Alpha, .Nu, .Alpha, .Beta, .Lambda, .Epsilon, .Psi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Zeta, .Alpha, .Kappa, .Chi, .Alpha, .Iota, .Epsilon],
    [.Sigma, .Pi, .Epsilon, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Eta, .Theta, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Iota, .Kappa, .Omega],
    [.Sigma, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Iota],
    [.Mu, .Epsilon],
    [.Mu, .Epsilon, .Iota, .Nu, .Alpha, .Iota]
  ]
theorem v2_41_pair : verseCount .Greek v2_41 = 105 ∧ verseTotal .Greek v2_41 = 11150 := ⟨rfl, rfl⟩

/-- Luke 19:6 (Pym 39, 4791). -/
def v2_42 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Pi, .Epsilon, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Beta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Delta, .Epsilon, .Xi, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Chi, .Alpha, .Iota, .Rho, .Omega, .Nu]
  ]
theorem v2_42_pair : verseCount .Greek v2_42 = 39 ∧ verseTotal .Greek v2_42 = 4791 := ⟨rfl, rfl⟩

/-- Luke 19:7 (Pym 72, 6673). -/
def v2_43 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Gamma, .Omicron, .Gamma, .Gamma, .Upsilon, .Zeta, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omega],
    [.Alpha, .Nu, .Delta, .Rho, .Iota],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Upsilon, .Sigma, .Alpha, .Iota]
  ]
theorem v2_43_pair : verseCount .Greek v2_43 = 72 ∧ verseTotal .Greek v2_43 = 6673 := ⟨rfl, rfl⟩

/-- Luke 19:8 (Pym 128, 17617). -/
def v2_44 : VerseOf .Greek := [
    [.Sigma, .Tau, .Alpha, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Zeta, .Alpha, .Kappa, .Chi, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Eta, .Mu, .Iota, .Sigma, .Iota, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Tau, .Omega, .Chi, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Omega, .Mu, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Iota],
    [.Epsilon, .Sigma, .Upsilon, .Kappa, .Omicron, .Phi, .Alpha, .Nu, .Tau, .Eta, .Sigma, .Alpha],
    [.Alpha, .Pi, .Omicron, .Delta, .Iota, .Delta, .Omega, .Mu, .Iota],
    [.Tau, .Epsilon, .Tau, .Rho, .Alpha, .Pi, .Lambda, .Omicron, .Upsilon, .Nu]
  ]
theorem v2_44_pair : verseCount .Greek v2_44 = 128 ∧ verseTotal .Greek v2_44 = 17617 := ⟨rfl, rfl⟩

/-- Luke 19:9 (Pym 87, 11770). -/
def v2_45 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha],
    [.Tau, .Omega],
    [.Omicron, .Iota, .Kappa, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Theta, .Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v2_45_pair : verseCount .Greek v2_45 = 87 ∧ verseTotal .Greek v2_45 = 11770 := ⟨rfl, rfl⟩

/-- Luke 19:10 (Pym 49, 6663). -/
def v2_46 : VerseOf .Greek := [
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Zeta, .Eta, .Tau, .Eta, .Sigma, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omega, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omega, .Lambda, .Omicron, .SigmaFinal]
  ]
theorem v2_46_pair : verseCount .Greek v2_46 = 49 ∧ verseTotal .Greek v2_46 = 6663 := ⟨rfl, rfl⟩

/-- Luke 19:11 (Pym 134, 13597). -/
def v2_47 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Chi, .Rho, .Eta, .Mu, .Alpha],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Alpha, .Phi, .Alpha, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v2_47_pair : verseCount .Greek v2_47 = 134 ∧ verseTotal .Greek v2_47 = 13597 := ⟨rfl, rfl⟩

/-- Luke 19:12 (Pym 81, 9626). -/
def v2_48 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Upsilon, .Gamma, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Omega, .Rho, .Alpha, .Nu],
    [.Mu, .Alpha, .Kappa, .Rho, .Alpha, .Nu],
    [.Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Iota]
  ]
theorem v2_48_pair : verseCount .Greek v2_48 = 81 ∧ verseTotal .Greek v2_48 = 9626 := ⟨rfl, rfl⟩

/-- Luke 19:13 (Pym 88, 10060). -/
def v2_49 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Delta, .Epsilon, .Kappa, .Alpha],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon, .Kappa, .Alpha],
    [.Mu, .Nu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Alpha, .Gamma, .Mu, .Alpha, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Nu],
    [.Omega],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Alpha, .Iota]
  ]
theorem v2_49_pair : verseCount .Greek v2_49 = 88 ∧ verseTotal .Greek v2_49 = 10060 := ⟨rfl, rfl⟩

/-- Luke 19:14 (Pym 99, 10999). -/
def v2_50 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Omicron, .Lambda, .Iota, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Mu, .Iota, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Omicron, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Phi],
    [.Eta, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v2_50_pair : verseCount .Greek v2_50 = 99 ∧ verseTotal .Greek v2_50 = 10999 := ⟨rfl, rfl⟩

/-- Luke 19:15 (Pym 133, 15119). -/
def v2_51 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Pi, .Alpha, .Nu, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Beta, .Omicron, .Nu, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Phi, .Omega, .Nu, .Eta, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Gamma, .Nu, .Omicron, .Iota],
    [.Tau, .Iota],
    [.Delta, .Iota, .Epsilon, .Pi, .Rho, .Alpha, .Gamma, .Mu, .Alpha, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Omicron]
  ]
theorem v2_51_pair : verseCount .Greek v2_51 = 133 ∧ verseTotal .Greek v2_51 = 15119 := ⟨rfl, rfl⟩

/-- Luke 19:16 (Pym 56, 5894). -/
def v2_52 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Eta],
    [.Mu, .Nu, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Kappa, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Rho, .Gamma, .Alpha, .Sigma, .Alpha, .Tau, .Omicron],
    [.Mu, .Nu, .Alpha, .SigmaFinal]
  ]
theorem v2_52_pair : verseCount .Greek v2_52 = 56 ∧ verseTotal .Greek v2_52 = 5894 := ⟨rfl, rfl⟩

/-- Luke 19:17 (Pym 82, 10878). -/
def v2_53 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Upsilon, .Gamma, .Epsilon],
    [.Alpha, .Gamma, .Alpha, .Theta, .Epsilon],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Chi, .Iota, .Sigma, .Tau, .Omega],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Iota, .Sigma, .Theta, .Iota],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Epsilon, .Pi, .Alpha, .Nu, .Omega],
    [.Delta, .Epsilon, .Kappa, .Alpha],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .Nu]
  ]
theorem v2_53_pair : verseCount .Greek v2_53 = 82 ∧ verseTotal .Greek v2_53 = 10878 := ⟨rfl, rfl⟩

/-- Luke 19:18 (Pym 51, 4638). -/
def v2_54 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Eta],
    [.Mu, .Nu, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Mu, .Nu, .Alpha, .SigmaFinal]
  ]
theorem v2_54_pair : verseCount .Greek v2_54 = 51 ∧ verseTotal .Greek v2_54 = 4638 := ⟨rfl, rfl⟩

/-- Luke 19:19 (Pym 41, 5635). -/
def v2_55 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Epsilon, .Pi, .Alpha, .Nu, .Omega],
    [.Gamma, .Iota, .Nu, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .Nu]
  ]
theorem v2_55_pair : verseCount .Greek v2_55 = 41 ∧ verseTotal .Greek v2_55 = 5635 := ⟨rfl, rfl⟩

/-- Luke 19:20 (Pym 64, 6331). -/
def v2_56 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Eta],
    [.Mu, .Nu, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Epsilon, .Iota, .Chi, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Sigma, .Omicron, .Upsilon, .Delta, .Alpha, .Rho, .Iota, .Omega]
  ]
theorem v2_56_pair : verseCount .Greek v2_56 = 64 ∧ verseTotal .Greek v2_56 = 6331 := ⟨rfl, rfl⟩

/-- Luke 19:21 (Pym 74, 7105). -/
def v2_57 : VerseOf .Greek := [
    [.Epsilon, .Phi, .Omicron, .Beta, .Omicron, .Upsilon, .Mu, .Eta, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Sigma, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Sigma, .Tau, .Eta, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Alpha, .Iota, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Theta, .Eta, .Kappa, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Rho, .Iota, .Zeta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Pi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal]
  ]
theorem v2_57_pair : verseCount .Greek v2_57 = 74 ∧ verseTotal .Greek v2_57 = 7105 := ⟨rfl, rfl⟩

/-- Luke 19:22 (Pym 109, 13813). -/
def v2_58 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Rho, .Iota, .Nu, .Omega],
    [.Sigma, .Epsilon],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Epsilon],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon],
    [.Eta, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Sigma, .Tau, .Eta, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Alpha, .Iota, .Rho, .Omega, .Nu],
    [.Omicron],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Theta, .Eta, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Rho, .Iota, .Zeta, .Omega, .Nu],
    [.Omicron],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Pi, .Epsilon, .Iota, .Rho, .Alpha]
  ]
theorem v2_58_pair : verseCount .Greek v2_58 = 109 ∧ verseTotal .Greek v2_58 = 13813 := ⟨rfl, rfl⟩

/-- Luke 19:23 (Pym 69, 8756). -/
def v2_59 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Delta, .Omega, .Kappa, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Rho, .Alpha, .Pi, .Epsilon, .Zeta, .Alpha, .Nu],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omicron, .Kappa, .Omega],
    [.Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Pi, .Rho, .Alpha, .Xi, .Alpha]
  ]
theorem v2_59_pair : verseCount .Greek v2_59 = 69 ∧ verseTotal .Greek v2_59 = 8756 := ⟨rfl, rfl⟩

/-- Luke 19:24 (Pym 67, 8032). -/
def v2_60 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Rho, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Mu, .Nu, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Tau, .Epsilon],
    [.Tau, .Omega],
    [.Tau, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon, .Kappa, .Alpha],
    [.Mu, .Nu, .Alpha, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Iota]
  ]
theorem v2_60_pair : verseCount .Greek v2_60 = 67 ∧ verseTotal .Greek v2_60 = 8032 := ⟨rfl, rfl⟩

/-- Luke 19:25 (Pym 29, 3154). -/
def v2_61 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Delta, .Epsilon, .Kappa, .Alpha],
    [.Mu, .Nu, .Alpha, .SigmaFinal]
  ]
theorem v2_61_pair : verseCount .Greek v2_61 = 29 ∧ verseTotal .Greek v2_61 = 3154 := ⟨rfl, rfl⟩

/-- Luke 19:26 (Pym 67, 8529). -/
def v2_62 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omega],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Iota],
    [.Delta, .Omicron, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Alpha, .Rho, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v2_62_pair : verseCount .Greek v2_62 = 67 ∧ verseTotal .Greek v2_62 = 8529 := ⟨rfl, rfl⟩

/-- Luke 19:27 (Pym 103, 13941). -/
def v2_63 : VerseOf .Greek := [
    [.Pi, .Lambda, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Theta, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Theta, .Epsilon, .Lambda, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Omega, .Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Phi, .Alpha, .Xi, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v2_63_pair : verseCount .Greek v2_63 = 103 ∧ verseTotal .Greek v2_63 = 13941 := ⟨rfl, rfl⟩

/-- Luke 19:28 (Pym 53, 5678). -/
def v2_64 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Omega, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha]
  ]
theorem v2_64_pair : verseCount .Greek v2_64 = 53 ∧ verseTotal .Greek v2_64 = 5678 := ⟨rfl, rfl⟩

/-- Luke 19:29 (Pym 91, 9436). -/
def v2_65 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Omega, .SigmaFinal],
    [.Eta, .Gamma, .Gamma, .Iota, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Beta, .Eta, .Theta, .Phi, .Alpha, .Gamma, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Eta, .Theta, .Alpha, .Nu, .Iota, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Iota, .Omega, .Nu],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Delta, .Upsilon, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu]
  ]
theorem v2_65_pair : verseCount .Greek v2_65 = 91 ∧ verseTotal .Greek v2_65 = 9436 := ⟨rfl, rfl⟩

/-- Luke 19:30 (Pym 126, 14569). -/
def v2_66 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Nu, .Alpha, .Nu, .Tau, .Iota],
    [.Kappa, .Omega, .Mu, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Eta],
    [.Epsilon, .Iota, .Sigma, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Eta, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Pi, .Omega, .Lambda, .Omicron, .Nu],
    [.Delta, .Epsilon, .Delta, .Epsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Phi],
    [.Omicron, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omega, .Pi, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Iota, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Alpha, .Gamma, .Epsilon, .Tau, .Epsilon]
  ]
theorem v2_66_pair : verseCount .Greek v2_66 = 126 ∧ verseTotal .Greek v2_66 = 14569 := ⟨rfl, rfl⟩

/-- Luke 19:31 (Pym 64, 9511). -/
def v2_67 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Rho, .Omega, .Tau, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Iota],
    [.Lambda, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota]
  ]
theorem v2_67_pair : verseCount .Greek v2_67 = 64 ∧ verseTotal .Greek v2_67 = 9511 := ⟨rfl, rfl⟩

/-- Luke 19:32 (Pym 47, 4417). -/
def v2_68 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Alpha, .Lambda, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v2_68_pair : verseCount .Greek v2_68 = 47 ∧ verseTotal .Greek v2_68 = 4417 := ⟨rfl, rfl⟩

/-- Luke 19:33 (Pym 65, 11038). -/
def v2_69 : VerseOf .Greek := [
    [.Lambda, .Upsilon, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Omega, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Iota],
    [.Lambda, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Omega, .Lambda, .Omicron, .Nu]
  ]
theorem v2_69_pair : verseCount .Greek v2_69 = 65 ∧ verseTotal .Greek v2_69 = 11038 := ⟨rfl, rfl⟩

/-- Luke 19:34 (Pym 34, 4042). -/
def v2_70 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota]
  ]
theorem v2_70_pair : verseCount .Greek v2_70 = 34 ∧ verseTotal .Greek v2_70 = 4042 := ⟨rfl, rfl⟩

/-- Luke 19:35 (Pym 84, 9360). -/
def v2_71 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Rho, .Iota, .Psi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Omega, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Beta, .Iota, .Beta, .Alpha, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu]
  ]
theorem v2_71_pair : verseCount .Greek v2_71 = 84 ∧ verseTotal .Greek v2_71 = 9360 := ⟨rfl, rfl⟩

/-- Luke 19:36 (Pym 51, 8431). -/
def v2_72 : VerseOf .Greek := [
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Epsilon, .Sigma, .Tau, .Rho, .Omega, .Nu, .Nu, .Upsilon, .Omicron, .Nu],
    [.Tau, .Alpha],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Alpha],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Delta, .Omega]
  ]
theorem v2_72_pair : verseCount .Greek v2_72 = 51 ∧ verseTotal .Greek v2_72 = 8431 := ⟨rfl, rfl⟩

/-- Luke 19:37 (Pym 137, 17844). -/
def v2_73 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Gamma, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Delta, .Eta],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Iota, .Omega, .Nu],
    [.Eta, .Rho, .Xi, .Alpha, .Nu, .Tau, .Omicron],
    [.Alpha, .Pi, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Eta, .Theta, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Chi, .Alpha, .Iota, .Rho, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Iota, .Nu, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Phi, .Omega, .Nu, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Pi, .Alpha, .Sigma, .Omega, .Nu],
    [.Omega, .Nu],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Omega, .Nu]
  ]
theorem v2_73_pair : verseCount .Greek v2_73 = 137 ∧ verseTotal .Greek v2_73 = 17844 := ⟨rfl, rfl⟩

/-- Luke 19:38 (Pym 83, 8966). -/
def v2_74 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Epsilon, .Nu],
    [.Upsilon, .Psi, .Iota, .Sigma, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v2_74_pair : verseCount .Greek v2_74 = 83 ∧ verseTotal .Greek v2_74 = 8966 := ⟨rfl, rfl⟩

/-- Luke 19:39 (Pym 79, 9793). -/
def v2_75 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Tau, .Iota, .Mu, .Eta, .Sigma, .Omicron, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v2_75_pair : verseCount .Greek v2_75 = 79 ∧ verseTotal .Greek v2_75 = 9793 := ⟨rfl, rfl⟩

/-- Luke 19:40 (Pym 64, 6458). -/
def v2_76 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Sigma, .Iota, .Omega, .Pi, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Lambda, .Iota, .Theta, .Omicron, .Iota],
    [.Kappa, .Rho, .Alpha, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v2_76_pair : verseCount .Greek v2_76 = 64 ∧ verseTotal .Greek v2_76 = 6458 := ⟨rfl, rfl⟩

/-- Luke 19:41 (Pym 39, 4327). -/
def v2_77 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Eta, .Gamma, .Gamma, .Iota, .Sigma, .Epsilon, .Nu],
    [.Iota, .Delta, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Epsilon, .Kappa, .Lambda, .Alpha, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v2_77_pair : verseCount .Greek v2_77 = 39 ∧ verseTotal .Greek v2_77 = 4327 := ⟨rfl, rfl⟩

/-- Luke 19:42 (Pym 72, 8845). -/
def v2_78 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota],
    [.Epsilon, .Gamma, .Nu, .Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .Nu],
    [.Nu, .Upsilon, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa, .Rho, .Upsilon, .Beta, .Eta],
    [.Alpha, .Pi, .Omicron],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omega, .Nu],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v2_78_pair : verseCount .Greek v2_78 = 72 ∧ verseTotal .Greek v2_78 = 8845 := ⟨rfl, rfl⟩

/-- Luke 19:43 (Pym 100, 10086). -/
def v2_79 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Eta, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Sigma, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Mu, .Beta, .Alpha, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Epsilon, .Chi, .Theta, .Rho, .Omicron, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Chi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha],
    [.Sigma, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Kappa, .Upsilon, .Kappa, .Lambda, .Omega, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Sigma, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Sigma, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Theta, .Epsilon, .Nu]
  ]
theorem v2_79_pair : verseCount .Greek v2_79 = 100 ∧ verseTotal .Greek v2_79 = 10086 := ⟨rfl, rfl⟩

/-- Luke 19:44 (Pym 103, 10907). -/
def v2_80 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Alpha, .Phi, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Sigma, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Phi, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Lambda, .Iota, .Theta, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Lambda, .Iota, .Theta, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Alpha, .Nu, .Theta],
    [.Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Nu, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Sigma, .Kappa, .Omicron, .Pi, .Eta, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v2_80_pair : verseCount .Greek v2_80 = 103 ∧ verseTotal .Greek v2_80 = 10907 := ⟨rfl, rfl⟩

/-- Luke 19:45 (Pym 49, 5553). -/
def v2_81 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Iota, .Epsilon, .Rho, .Omicron, .Nu],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omega, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v2_81_pair : verseCount .Greek v2_81 = 49 ∧ verseTotal .Greek v2_81 = 5553 := ⟨rfl, rfl⟩

/-- Luke 19:46 (Pym 86, 9903). -/
def v2_82 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Omicron, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Eta, .SigmaFinal],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Sigma, .Pi, .Eta, .Lambda, .Alpha, .Iota, .Omicron, .Nu],
    [.Lambda, .Eta, .Sigma, .Tau, .Omega, .Nu]
  ]
theorem v2_82_pair : verseCount .Greek v2_82 = 86 ∧ verseTotal .Greek v2_82 = 9903 := ⟨rfl, rfl⟩

/-- Luke 19:47 (Pym 98, 10583). -/
def v2_83 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Theta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon]
  ]
theorem v2_83_pair : verseCount .Greek v2_83 = 98 ∧ verseTotal .Greek v2_83 = 10583 := ⟨rfl, rfl⟩

/-- Luke 19:48 (Pym 60, 7939). -/
def v2_84 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Chi],
    [.Epsilon, .Upsilon, .Rho, .Iota, .Sigma, .Kappa, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Omicron],
    [.Lambda, .Alpha, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Pi, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Kappa, .Rho, .Epsilon, .Mu, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omega, .Nu]
  ]
theorem v2_84_pair : verseCount .Greek v2_84 = 60 ∧ verseTotal .Greek v2_84 = 7939 := ⟨rfl, rfl⟩

/-- Luke 20:1 (Pym 127, 14072). -/
def v2_85 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Mu, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Omega, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v2_85_pair : verseCount .Greek v2_85 = 127 ∧ verseTotal .Greek v2_85 = 14072 := ⟨rfl, rfl⟩

/-- Luke 20:2 (Pym 92, 9093). -/
def v2_86 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Omicron, .Iota, .Alpha],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .SigmaFinal],
    [.Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Omicron, .Iota],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v2_86_pair : verseCount .Greek v2_86 = 92 ∧ verseTotal .Greek v2_86 = 9093 := ⟨rfl, rfl⟩

/-- Luke 20:3 (Pym 59, 6938). -/
def v2_87 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Rho, .Omega, .Tau, .Eta, .Sigma, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Tau, .Epsilon],
    [.Mu, .Omicron, .Iota]
  ]
theorem v2_87_pair : verseCount .Greek v2_87 = 59 ∧ verseTotal .Greek v2_87 = 6938 := ⟨rfl, rfl⟩

/-- Luke 20:4 (Pym 39, 5562). -/
def v2_88 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Mu, .Alpha],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Xi],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Eta],
    [.Epsilon, .Xi],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu]
  ]
theorem v2_88_pair : verseCount .Greek v2_88 = 39 ∧ verseTotal .Greek v2_88 = 5562 := ⟨rfl, rfl⟩

/-- Luke 20:5 (Pym 85, 10491). -/
def v2_89 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Alpha, .Nu, .Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Iota, .Pi, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Xi],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Epsilon, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v2_89_pair : verseCount .Greek v2_89 = 85 ∧ verseTotal .Greek v2_89 = 10491 := ⟨rfl, rfl⟩

/-- Luke 20:6 (Pym 85, 8074). -/
def v2_90 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Xi],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Omicron],
    [.Lambda, .Alpha, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Iota, .Theta, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Pi, .Epsilon, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .Nu],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota]
  ]
theorem v2_90_pair : verseCount .Greek v2_90 = 85 ∧ verseTotal .Greek v2_90 = 8074 := ⟨rfl, rfl⟩

/-- Luke 20:7 (Pym 28, 862). -/
def v2_91 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu, .Alpha, .Iota],
    [.Pi, .Omicron, .Theta, .Epsilon, .Nu]
  ]
theorem v2_91_pair : verseCount .Greek v2_91 = 28 ∧ verseTotal .Greek v2_91 = 862 := ⟨rfl, rfl⟩

/-- Luke 20:8 (Pym 58, 7669). -/
def v2_92 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Omicron, .Iota, .Alpha],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Omicron, .Iota, .Omega]
  ]
theorem v2_92_pair : verseCount .Greek v2_92 = 58 ∧ verseTotal .Greek v2_92 = 7669 := ⟨rfl, rfl⟩

/-- Luke 20:9 (Pym 118, 12778). -/
def v2_93 : VerseOf .Greek := [
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Phi, .Upsilon, .Tau, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omega, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Delta, .Epsilon, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Gamma, .Epsilon, .Omega, .Rho, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Delta, .Eta, .Mu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Kappa, .Alpha, .Nu, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v2_93_pair : verseCount .Greek v2_93 = 118 ∧ verseTotal .Greek v2_93 = 12778 := ⟨rfl, rfl⟩

/-- Luke 20:10 (Pym 121, 15725). -/
def v2_94 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota, .Rho, .Omega],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Gamma, .Epsilon, .Omega, .Rho, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Omega, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Gamma, .Epsilon, .Omega, .Rho, .Gamma, .Omicron, .Iota],
    [.Epsilon, .Xi, .Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Delta, .Epsilon, .Iota, .Rho, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Epsilon, .Nu, .Omicron, .Nu]
  ]
theorem v2_94_pair : verseCount .Greek v2_94 = 121 ∧ verseTotal .Greek v2_94 = 15725 := ⟨rfl, rfl⟩

/-- Luke 20:11 (Pym 82, 5931). -/
def v2_95 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Theta, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .Iota],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Nu],
    [.Delta, .Epsilon, .Iota, .Rho, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Tau, .Iota, .Mu, .Alpha, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Kappa, .Epsilon, .Nu, .Omicron, .Nu]
  ]
theorem v2_95_pair : verseCount .Greek v2_95 = 82 ∧ verseTotal .Greek v2_95 = 5931 := ⟨rfl, rfl⟩

/-- Luke 20:12 (Pym 59, 5977). -/
def v2_96 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Theta, .Epsilon, .Tau, .Omicron],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Rho, .Alpha, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Beta, .Alpha, .Lambda, .Omicron, .Nu]
  ]
theorem v2_96_pair : verseCount .Greek v2_96 = 59 ∧ verseTotal .Greek v2_96 = 5977 := ⟨rfl, rfl⟩

/-- Luke 20:13 (Pym 83, 12146). -/
def v2_97 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega],
    [.Pi, .Epsilon, .Mu, .Psi, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Nu],
    [.Iota, .Sigma, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu, .Tau, .Rho, .Alpha, .Pi, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v2_97_pair : verseCount .Greek v2_97 = 83 ∧ verseTotal .Greek v2_97 = 12146 := ⟨rfl, rfl⟩

/-- Luke 20:14 (Pym 118, 11379). -/
def v2_98 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Gamma, .Epsilon, .Omega, .Rho, .Gamma, .Omicron, .Iota],
    [.Delta, .Iota, .Epsilon, .Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Omega, .Mu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Eta, .Mu, .Omega, .Nu],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Iota, .Alpha]
  ]
theorem v2_98_pair : verseCount .Greek v2_98 = 118 ∧ verseTotal .Greek v2_98 = 11379 := ⟨rfl, rfl⟩

/-- Luke 20:15 (Pym 80, 10078). -/
def v2_99 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Xi, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .Nu],
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omega, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v2_99_pair : verseCount .Greek v2_99 = 80 ∧ verseTotal .Greek v2_99 = 10078 := ⟨rfl, rfl⟩

/-- Luke 20:16 (Pym 90, 10455). -/
def v2_100 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Gamma, .Epsilon, .Omega, .Rho, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omega, .Nu, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Iota, .Tau, .Omicron]
  ]
theorem v2_100_pair : verseCount .Greek v2_100 = 90 ∧ verseTotal .Greek v2_100 = 10455 := ⟨rfl, rfl⟩

/-- Luke 20:17 (Pym 112, 10646). -/
def v2_101 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Mu, .Beta, .Lambda, .Epsilon, .Psi, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Lambda, .Iota, .Theta, .Omicron, .Nu],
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
theorem v2_101_pair : verseCount .Greek v2_101 = 112 ∧ verseTotal .Greek v2_101 = 10646 := ⟨rfl, rfl⟩

/-- Luke 20:18 (Pym 64, 5910). -/
def v2_102 : VerseOf .Greek := [
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Pi, .Epsilon, .Sigma, .Omega, .Nu],
    [.Epsilon, .Pi],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Iota, .Theta, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Nu, .Theta, .Lambda, .Alpha, .Sigma, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Phi],
    [.Omicron, .Nu],
    [.Delta],
    [.Alpha, .Nu],
    [.Pi, .Epsilon, .Sigma, .Eta],
    [.Lambda, .Iota, .Kappa, .Mu, .Eta, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v2_102_pair : verseCount .Greek v2_102 = 64 ∧ verseTotal .Greek v2_102 = 5910 := ⟨rfl, rfl⟩

/-- Luke 20:19 (Pym 139, 13799). -/
def v2_103 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Zeta, .Eta, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Beta, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Eta],
    [.Omega, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Phi, .Omicron, .Beta, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Epsilon, .Gamma, .Nu, .Omega, .Sigma, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v2_103_pair : verseCount .Greek v2_103 = 139 ∧ verseTotal .Greek v2_103 = 13799 := ⟨rfl, rfl⟩

/-- Luke 20:20 (Pym 143, 16067). -/
def v2_104 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Tau, .Eta, .Rho, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Epsilon, .Gamma, .Kappa, .Alpha, .Theta, .Epsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Pi, .Iota, .Lambda, .Alpha, .Beta, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Rho, .Chi, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Eta, .Gamma, .Epsilon, .Mu, .Omicron, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v2_104_pair : verseCount .Greek v2_104 = 143 ∧ verseTotal .Greek v2_104 = 16067 := ⟨rfl, rfl⟩

/-- Luke 20:21 (Pym 126, 10779). -/
def v2_105 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon],
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Rho, .Theta, .Omega, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Pi],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v2_105_pair : verseCount .Greek v2_105 = 126 ∧ verseTotal .Greek v2_105 = 10779 := ⟨rfl, rfl⟩

/-- Luke 20:22 (Pym 32, 3024). -/
def v2_106 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Iota],
    [.Phi, .Omicron, .Rho, .Omicron, .Nu],
    [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Eta],
    [.Omicron, .Upsilon]
  ]
theorem v2_106_pair : verseCount .Greek v2_106 = 32 ∧ verseTotal .Greek v2_106 = 3024 := ⟨rfl, rfl⟩

/-- Luke 20:23 (Pym 45, 5505). -/
def v2_107 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha, .Nu, .Omicron, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Nu, .Omicron, .Upsilon, .Rho, .Gamma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v2_107_pair : verseCount .Greek v2_107 = 45 ∧ verseTotal .Greek v2_107 = 5505 := ⟨rfl, rfl⟩

/-- Luke 20:24 (Pym 72, 4599). -/
def v2_108 : VerseOf .Greek := [
    [.Delta, .Epsilon, .Iota, .Xi, .Alpha, .Tau, .Epsilon],
    [.Mu, .Omicron, .Iota],
    [.Delta, .Eta, .Nu, .Alpha, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Epsilon, .Iota, .Kappa, .Omicron, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Gamma, .Rho, .Alpha, .Phi, .Eta, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v2_108_pair : verseCount .Greek v2_108 = 72 ∧ verseTotal .Greek v2_108 = 4599 := ⟨rfl, rfl⟩

/-- Luke 20:25 (Pym 65, 8205). -/
def v2_109 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .Nu, .Upsilon, .Nu],
    [.Alpha, .Pi, .Omicron, .Delta, .Omicron, .Tau, .Epsilon],
    [.Tau, .Alpha],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v2_109_pair : verseCount .Greek v2_109 = 65 ∧ verseTotal .Greek v2_109 = 8205 := ⟨rfl, rfl⟩

/-- Luke 20:26 (Pym 90, 9416). -/
def v2_110 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Iota, .Sigma, .Chi, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota, .Lambda, .Alpha, .Beta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu, .Alpha, .Nu, .Tau, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Iota, .Gamma, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v2_110_pair : verseCount .Greek v2_110 = 90 ∧ verseTotal .Greek v2_110 = 9416 := ⟨rfl, rfl⟩

/-- Luke 20:27 (Pym 78, 8817). -/
def v2_111 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Alpha, .Delta, .Delta, .Omicron, .Upsilon, .Kappa, .Alpha, .Iota, .Omega, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Tau, .Iota, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v2_111_pair : verseCount .Greek v2_111 = 78 ∧ verseTotal .Greek v2_111 = 8817 := ⟨rfl, rfl⟩

/-- Luke 20:28 (Pym 145, 16835). -/
def v2_112 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Gamma, .Rho, .Alpha, .Psi, .Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Eta],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Tau, .Epsilon, .Kappa, .Nu, .Omicron, .SigmaFinal],
    [.Eta],
    [.Iota, .Nu, .Alpha],
    [.Lambda, .Alpha, .Beta, .Eta],
    [.Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Eta],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha],
    [.Tau, .Omega],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_112_pair : verseCount .Greek v2_112 = 145 ∧ verseTotal .Greek v2_112 = 16835 := ⟨rfl, rfl⟩

/-- Luke 20:29 (Pym 55, 5651). -/
def v2_113 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Nu],
    [.Alpha, .Tau, .Epsilon, .Kappa, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v2_113_pair : verseCount .Greek v2_113 = 55 ∧ verseTotal .Greek v2_113 = 5651 := ⟨rfl, rfl⟩

/-- Luke 20:30 (Pym 12, 1185). -/
def v2_114 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v2_114_pair : verseCount .Greek v2_114 = 12 ∧ verseTotal .Greek v2_114 = 1185 := ⟨rfl, rfl⟩

/-- Luke 20:31 (Pym 66, 6849). -/
def v2_115 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Omega, .Sigma, .Alpha, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Lambda, .Iota, .Pi, .Omicron, .Nu],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Omicron, .Nu]
  ]
theorem v2_115_pair : verseCount .Greek v2_115 = 66 ∧ verseTotal .Greek v2_115 = 6849 := ⟨rfl, rfl⟩

/-- Luke 20:32 (Pym 23, 1826). -/
def v2_116 : VerseOf .Greek := [
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Nu]
  ]
theorem v2_116_pair : verseCount .Greek v2_116 = 23 ∧ verseTotal .Greek v2_116 = 1826 := ⟨rfl, rfl⟩

/-- Luke 20:33 (Pym 68, 7880). -/
def v2_117 : VerseOf .Greek := [
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Gamma, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Epsilon, .Sigma, .Chi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha]
  ]
theorem v2_117_pair : verseCount .Greek v2_117 = 68 ∧ verseTotal .Greek v2_117 = 7880 := ⟨rfl, rfl⟩

/-- Luke 20:34 (Pym 64, 7641). -/
def v2_118 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Gamma, .Alpha, .Mu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Mu, .Iota, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v2_118_pair : verseCount .Greek v2_118 = 64 ∧ verseTotal .Greek v2_118 = 7641 := ⟨rfl, rfl⟩

/-- Luke 20:35 (Pym 92, 12347). -/
def v2_119 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Xi, .Iota, .Omega, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Upsilon],
    [.Tau, .Upsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Gamma, .Alpha, .Mu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Gamma, .Alpha, .Mu, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v2_119_pair : verseCount .Greek v2_119 = 92 ∧ verseTotal .Greek v2_119 = 12347 := ⟨rfl, rfl⟩

/-- Luke 20:36 (Pym 82, 7362). -/
def v2_120 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Tau, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Nu, .Tau, .Alpha, .Iota],
    [.Iota, .Sigma, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v2_120_pair : verseCount .Greek v2_120 = 82 ∧ verseTotal .Greek v2_120 = 7362 := ⟨rfl, rfl⟩

/-- Luke 20:37 (Pym 101, 8888). -/
def v2_121 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Mu, .Eta, .Nu, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Beta, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Iota, .Sigma, .Alpha, .Alpha, .Kappa],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta]
  ]
theorem v2_121_pair : verseCount .Greek v2_121 = 101 ∧ verseTotal .Greek v2_121 = 8888 := ⟨rfl, rfl⟩

/-- Luke 20:38 (Pym 48, 7750). -/
def v2_122 : VerseOf .Greek := [
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Zeta, .Omega, .Nu, .Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Zeta, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v2_122_pair : verseCount .Greek v2_122 = 48 ∧ verseTotal .Greek v2_122 = 7750 := ⟨rfl, rfl⟩

/-- Luke 20:39 (Pym 56, 5682). -/
def v2_123 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Alpha, .SigmaFinal]
  ]
theorem v2_123_pair : verseCount .Greek v2_123 = 56 ∧ verseTotal .Greek v2_123 = 5682 := ⟨rfl, rfl⟩

/-- Luke 20:40 (Pym 34, 4895). -/
def v2_124 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Tau, .Omicron, .Lambda, .Mu, .Omega, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Rho, .Omega, .Tau, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu]
  ]
theorem v2_124_pair : verseCount .Greek v2_124 = 34 ∧ verseTotal .Greek v2_124 = 4895 := ⟨rfl, rfl⟩

/-- Luke 20:41 (Pym 52, 6603). -/
def v2_125 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omega, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Upsilon, .Iota, .Omicron, .Nu]
  ]
theorem v2_125_pair : verseCount .Greek v2_125 = 52 ∧ verseTotal .Greek v2_125 = 6603 := ⟨rfl, rfl⟩

/-- Luke 20:42 (Pym 68, 9921). -/
def v2_126 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Beta, .Iota, .Beta, .Lambda, .Omega],
    [.Psi, .Alpha, .Lambda, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Omicron, .Upsilon],
    [.Epsilon, .Kappa],
    [.Delta, .Epsilon, .Xi, .Iota, .Omega, .Nu],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v2_126_pair : verseCount .Greek v2_126 = 68 ∧ verseTotal .Greek v2_126 = 9921 := ⟨rfl, rfl⟩

/-- Luke 20:43 (Pym 41, 8547). -/
def v2_127 : VerseOf .Greek := [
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
theorem v2_127_pair : verseCount .Greek v2_127 = 41 ∧ verseTotal .Greek v2_127 = 8547 := ⟨rfl, rfl⟩

/-- Luke 20:44 (Pym 44, 6003). -/
def v2_128 : VerseOf .Greek := [
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v2_128_pair : verseCount .Greek v2_128 = 44 ∧ verseTotal .Greek v2_128 = 6003 := ⟨rfl, rfl⟩

/-- Luke 20:45 (Pym 41, 4461). -/
def v2_129 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v2_129_pair : verseCount .Greek v2_129 = 41 ∧ verseTotal .Greek v2_129 = 4461 := ⟨rfl, rfl⟩

/-- Luke 20:46 (Pym 151, 19242). -/
def v2_130 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Theta, .Epsilon, .Lambda, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Sigma, .Tau, .Omicron, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Iota, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Kappa, .Alpha, .Theta, .Epsilon, .Delta, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Kappa, .Lambda, .Iota, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon, .Iota, .Pi, .Nu, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v2_130_pair : verseCount .Greek v2_130 = 151 ∧ verseTotal .Greek v2_130 = 19242 := ⟨rfl, rfl⟩

/-- Luke 20:47 (Pym 90, 11340). -/
def v2_131 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Theta, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Chi, .Eta, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Mu, .Alpha, .Kappa, .Rho, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Lambda, .Eta, .Mu, .Psi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Rho, .Iota, .Mu, .Alpha]
  ]
theorem v2_131_pair : verseCount .Greek v2_131 = 90 ∧ verseTotal .Greek v2_131 = 11340 := ⟨rfl, rfl⟩

/-- Luke 21:1 (Pym 66, 8691). -/
def v2_132 : VerseOf .Greek := [
    [.Alpha, .Nu, .Alpha, .Beta, .Lambda, .Epsilon, .Psi, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Gamma, .Alpha, .Zeta, .Omicron, .Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Iota, .Omicron, .Nu],
    [.Tau, .Alpha],
    [.Delta, .Omega, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v2_132_pair : verseCount .Greek v2_132 = 66 ∧ verseTotal .Greek v2_132 = 8691 := ⟨rfl, rfl⟩

/-- Luke 21:2 (Pym 45, 3813). -/
def v2_133 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Chi, .Eta, .Rho, .Alpha, .Nu],
    [.Pi, .Epsilon, .Nu, .Iota, .Chi, .Rho, .Alpha, .Nu],
    [.Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Lambda, .Epsilon, .Pi, .Tau, .Alpha],
    [.Delta, .Upsilon, .Omicron]
  ]
theorem v2_133_pair : verseCount .Greek v2_133 = 45 ∧ verseTotal .Greek v2_133 = 3813 := ⟨rfl, rfl⟩

/-- Luke 21:3 (Pym 58, 7788). -/
def v2_134 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Omega, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Eta],
    [.Chi, .Eta, .Rho, .Alpha],
    [.Eta],
    [.Pi, .Tau, .Omega, .Chi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Nu]
  ]
theorem v2_134_pair : verseCount .Greek v2_134 = 58 ∧ verseTotal .Greek v2_134 = 7788 := ⟨rfl, rfl⟩

/-- Luke 21:4 (Pym 105, 12548). -/
def v2_135 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Beta, .Alpha, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Delta, .Omega, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Beta, .Iota, .Omicron, .Nu],
    [.Omicron, .Nu],
    [.Epsilon, .Iota, .Chi, .Epsilon, .Nu],
    [.Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Nu]
  ]
theorem v2_135_pair : verseCount .Greek v2_135 = 105 ∧ verseTotal .Greek v2_135 = 12548 := ⟨rfl, rfl⟩

/-- Luke 21:5 (Pym 71, 6364). -/
def v2_136 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Nu, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Lambda, .Iota, .Theta, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Theta, .Eta, .Mu, .Alpha, .Sigma, .Iota, .Nu],
    [.Kappa, .Epsilon, .Kappa, .Omicron, .Sigma, .Mu, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu]
  ]
theorem v2_136_pair : verseCount .Greek v2_136 = 71 ∧ verseTotal .Greek v2_136 = 6364 := ⟨rfl, rfl⟩

/-- Luke 21:6 (Pym 77, 8555). -/
def v2_137 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Alpha],
    [.Theta, .Epsilon, .Omega, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Phi, .Epsilon, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Lambda, .Iota, .Theta, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Lambda, .Iota, .Theta, .Omega],
    [.Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Upsilon, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v2_137_pair : verseCount .Greek v2_137 = 77 ∧ verseTotal .Greek v2_137 = 8555 := ⟨rfl, rfl⟩

/-- Luke 21:7 (Pym 87, 8731). -/
def v2_138 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota],
    [.Tau, .Omicron],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Eta],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v2_138_pair : verseCount .Greek v2_138 = 87 ∧ verseTotal .Greek v2_138 = 8731 := ⟨rfl, rfl⟩

/-- Luke 21:8 (Pym 113, 10779). -/
def v2_139 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Eta],
    [.Pi, .Lambda, .Alpha, .Nu, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Gamma, .Gamma, .Iota, .Kappa, .Epsilon, .Nu],
    [.Mu, .Eta],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Eta, .Tau, .Epsilon],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v2_139_pair : verseCount .Greek v2_139 = 113 ∧ verseTotal .Greek v2_139 = 10779 := ⟨rfl, rfl⟩

/-- Luke 21:9 (Pym 91, 10176). -/
def v2_140 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Eta, .Tau, .Epsilon],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Mu, .Eta],
    [.Pi, .Tau, .Omicron, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Delta, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omicron],
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal]
  ]
theorem v2_140_pair : verseCount .Greek v2_140 = 91 ∧ verseTotal .Greek v2_140 = 10176 := ⟨rfl, rfl⟩

/-- Luke 21:10 (Pym 62, 3847). -/
def v2_141 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Theta, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi],
    [.Epsilon, .Theta, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v2_141_pair : verseCount .Greek v2_141 = 62 ∧ verseTotal .Greek v2_141 = 3847 := ⟨rfl, rfl⟩

/-- Luke 21:11 (Pym 88, 6878). -/
def v2_142 : VerseOf .Greek := [
    [.Sigma, .Epsilon, .Iota, .Sigma, .Mu, .Omicron, .Iota],
    [.Tau, .Epsilon],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Iota, .Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Omicron, .Iota, .Mu, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Phi, .Omicron, .Beta, .Eta, .Tau, .Rho, .Alpha],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Alpha, .Pi],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota]
  ]
theorem v2_142_pair : verseCount .Greek v2_142 = 88 ∧ verseTotal .Greek v2_142 = 6878 := ⟨rfl, rfl⟩

/-- Luke 21:12 (Pym 150, 18546). -/
def v2_143 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Beta, .Alpha, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Phi],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Omega, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Alpha, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Gamma, .Epsilon, .Mu, .Omicron, .Nu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v2_143_pair : verseCount .Greek v2_143 = 150 ∧ verseTotal .Greek v2_143 = 18546 := ⟨rfl, rfl⟩

/-- Luke 21:13 (Pym 26, 2463). -/
def v2_144 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Beta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Omicron, .Nu]
  ]
theorem v2_144_pair : verseCount .Greek v2_144 = 26 ∧ verseTotal .Greek v2_144 = 2463 := ⟨rfl, rfl⟩

/-- Luke 21:14 (Pym 49, 4110). -/
def v2_145 : VerseOf .Greek := [
    [.Theta, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Mu, .Eta],
    [.Pi, .Rho, .Omicron, .Mu, .Epsilon, .Lambda, .Epsilon, .Tau, .Alpha, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omicron, .Gamma, .Eta, .Theta, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v2_145_pair : verseCount .Greek v2_145 = 49 ∧ verseTotal .Greek v2_145 = 4110 := ⟨rfl, rfl⟩

/-- Luke 21:15 (Pym 86, 9497). -/
def v2_146 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Omega, .Sigma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha, .Nu],
    [.Eta],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Alpha, .Nu, .Tau, .Iota, .Sigma, .Tau, .Eta, .Nu, .Alpha, .Iota],
    [.Eta],
    [.Alpha, .Nu, .Tau, .Epsilon, .Iota, .Pi, .Epsilon, .Iota, .Nu],
    [.Alpha, .Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Tau, .Iota, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v2_146_pair : verseCount .Greek v2_146 = 86 ∧ verseTotal .Greek v2_146 = 9497 := ⟨rfl, rfl⟩

/-- Luke 21:16 (Pym 77, 10121). -/
def v2_147 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Theta, .Eta, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Gamma, .Omicron, .Nu, .Epsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Gamma, .Gamma, .Epsilon, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Iota, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omega, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v2_147_pair : verseCount .Greek v2_147 = 77 ∧ verseTotal .Greek v2_147 = 10121 := ⟨rfl, rfl⟩

/-- Luke 21:17 (Pym 41, 4307). -/
def v2_148 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Mu, .Iota, .Sigma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v2_148_pair : verseCount .Greek v2_148 = 41 ∧ verseTotal .Greek v2_148 = 4307 := ⟨rfl, rfl⟩

/-- Luke 21:18 (Pym 35, 3815). -/
def v2_149 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Rho, .Iota, .Xi],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Alpha, .Pi, .Omicron, .Lambda, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v2_149_pair : verseCount .Greek v2_149 = 35 ∧ verseTotal .Greek v2_149 = 3815 := ⟨rfl, rfl⟩

/-- Luke 21:19 (Pym 35, 6806). -/
def v2_150 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Tau, .Eta, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Psi, .Upsilon, .Chi, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v2_150_pair : verseCount .Greek v2_150 = 35 ∧ verseTotal .Greek v2_150 = 6806 := ⟨rfl, rfl⟩

/-- Luke 21:20 (Pym 79, 9766). -/
def v2_151 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Iota, .Delta, .Eta, .Tau, .Epsilon],
    [.Kappa, .Upsilon, .Kappa, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Omicron, .Pi, .Epsilon, .Delta, .Omega, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Gamma, .Nu, .Omega, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Gamma, .Gamma, .Iota, .Kappa, .Epsilon, .Nu],
    [.Eta],
    [.Epsilon, .Rho, .Eta, .Mu, .Omega, .Sigma, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v2_151_pair : verseCount .Greek v2_151 = 79 ∧ verseTotal .Greek v2_151 = 9766 := ⟨rfl, rfl⟩

/-- Luke 21:21 (Pym 103, 15178). -/
def v2_152 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha],
    [.Phi, .Epsilon, .Upsilon, .Gamma, .Epsilon, .Tau, .Omega, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Omicron, .Rho, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Chi, .Omega, .Rho, .Epsilon, .Iota, .Tau, .Omega, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Chi, .Omega, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Rho, .Chi, .Epsilon, .Sigma, .Theta, .Omega, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v2_152_pair : verseCount .Greek v2_152 = 103 ∧ verseTotal .Greek v2_152 = 15178 := ⟨rfl, rfl⟩

/-- Luke 21:22 (Pym 58, 4950). -/
def v2_153 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Delta, .Iota, .Kappa, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Eta, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Alpha]
  ]
theorem v2_153_pair : verseCount .Greek v2_153 = 58 ∧ verseTotal .Greek v2_153 = 4950 := ⟨rfl, rfl⟩

/-- Luke 21:23 (Pym 109, 11473). -/
def v2_154 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Gamma, .Alpha, .Sigma, .Tau, .Rho, .Iota],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Theta, .Eta, .Lambda, .Alpha, .Zeta, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Nu, .Alpha, .Gamma, .Kappa, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Rho, .Gamma, .Eta],
    [.Tau, .Omega],
    [.Lambda, .Alpha, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega]
  ]
theorem v2_154_pair : verseCount .Greek v2_154 = 109 ∧ verseTotal .Greek v2_154 = 11473 := ⟨rfl, rfl⟩

/-- Luke 21:24 (Pym 124, 14941). -/
def v2_155 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Sigma, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .Iota],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Mu, .Alpha, .Chi, .Alpha, .Iota, .Rho, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota, .Chi, .Mu, .Alpha, .Lambda, .Omega, .Tau, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Tau, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta],
    [.Upsilon, .Pi, .Omicron],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Omicron, .Upsilon],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Iota],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu]
  ]
theorem v2_155_pair : verseCount .Greek v2_155 = 124 ∧ verseTotal .Greek v2_155 = 14941 := ⟨rfl, rfl⟩

/-- Luke 21:25 (Pym 93, 9141). -/
def v2_156 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Epsilon, .Nu],
    [.Eta, .Lambda, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Epsilon, .Lambda, .Eta, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Sigma, .Tau, .Rho, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Omicron, .Chi, .Eta],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron, .Rho, .Iota, .Alpha],
    [.Eta, .Chi, .Omicron, .Upsilon, .SigmaFinal],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Alpha, .Lambda, .Omicron, .Upsilon]
  ]
theorem v2_156_pair : verseCount .Greek v2_156 = 93 ∧ verseTotal .Greek v2_156 = 9141 := ⟨rfl, rfl⟩

/-- Luke 21:26 (Pym 101, 15656). -/
def v2_157 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Psi, .Upsilon, .Chi, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Omicron, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta],
    [.Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu],
    [.Sigma, .Alpha, .Lambda, .Epsilon, .Upsilon, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v2_157_pair : verseCount .Greek v2_157 = 101 ∧ verseTotal .Greek v2_157 = 15656 := ⟨rfl, rfl⟩

/-- Luke 21:27 (Pym 75, 9417). -/
def v2_158 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Omicron, .Psi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Nu, .Epsilon, .Phi, .Epsilon, .Lambda, .Eta],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta, .SigmaFinal]
  ]
theorem v2_158_pair : verseCount .Greek v2_158 = 75 ∧ verseTotal .Greek v2_158 = 9417 := ⟨rfl, rfl⟩

/-- Luke 21:28 (Pym 86, 12408). -/
def v2_159 : VerseOf .Greek := [
    [.Alpha, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Kappa, .Upsilon, .Psi, .Alpha, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Alpha, .Rho, .Alpha, .Tau, .Epsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Delta, .Iota, .Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Gamma, .Iota, .Zeta, .Epsilon, .Iota],
    [.Eta],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Tau, .Rho, .Omega, .Sigma, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v2_159_pair : verseCount .Greek v2_159 = 86 ∧ verseTotal .Greek v2_159 = 12408 := ⟨rfl, rfl⟩

/-- Luke 21:29 (Pym 52, 3792). -/
def v2_160 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Delta, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Upsilon, .Kappa, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Delta, .Epsilon, .Nu, .Delta, .Rho, .Alpha]
  ]
theorem v2_160_pair : verseCount .Greek v2_160 = 52 ∧ verseTotal .Greek v2_160 = 3792 := ⟨rfl, rfl⟩

/-- Luke 21:30 (Pym 66, 8306). -/
def v2_161 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Lambda, .Omega, .Sigma, .Iota, .Nu],
    [.Eta, .Delta, .Eta],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Phi],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Delta, .Eta],
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v2_161_pair : verseCount .Greek v2_161 = 66 ∧ verseTotal .Greek v2_161 = 8306 := ⟨rfl, rfl⟩

/-- Luke 21:31 (Pym 73, 8905). -/
def v2_162 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Iota, .Delta, .Eta, .Tau, .Epsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Gamma, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Alpha],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v2_162_pair : verseCount .Greek v2_162 = 73 ∧ verseTotal .Greek v2_162 = 8905 := ⟨rfl, rfl⟩

/-- Luke 21:32 (Pym 53, 5214). -/
def v2_163 : VerseOf .Greek := [
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Theta, .Eta],
    [.Eta],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v2_163_pair : verseCount .Greek v2_163 = 53 ∧ verseTotal .Greek v2_163 = 5214 := ⟨rfl, rfl⟩

/-- Luke 21:33 (Pym 56, 4815). -/
def v2_164 : VerseOf .Greek := [
    [.Omicron],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Gamma, .Eta],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v2_164_pair : verseCount .Greek v2_164 = 56 ∧ verseTotal .Greek v2_164 = 4815 := ⟨rfl, rfl⟩

/-- Luke 21:34 (Pym 120, 10623). -/
def v2_165 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Eta, .Pi, .Omicron, .Tau, .Epsilon],
    [.Beta, .Alpha, .Rho, .Eta, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Iota],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Kappa, .Rho, .Alpha, .Iota, .Pi, .Alpha, .Lambda, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Rho, .Iota, .Mu, .Nu, .Alpha, .Iota, .SigmaFinal],
    [.Beta, .Iota, .Omega, .Tau, .Iota, .Kappa, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Eta],
    [.Epsilon, .Phi],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Iota, .Phi, .Nu, .Iota, .Delta, .Iota, .Omicron, .SigmaFinal],
    [.Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta]
  ]
theorem v2_165_pair : verseCount .Greek v2_165 = 120 ∧ verseTotal .Greek v2_165 = 10623 := ⟨rfl, rfl⟩

/-- Luke 21:35 (Pym 69, 7907). -/
def v2_166 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Pi, .Alpha, .Gamma, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v2_166_pair : verseCount .Greek v2_166 = 69 ∧ verseTotal .Greek v2_166 = 7907 := ⟨rfl, rfl⟩

/-- Luke 21:36 (Pym 120, 13390). -/
def v2_167 : VerseOf .Greek := [
    [.Alpha, .Gamma, .Rho, .Upsilon, .Pi, .Nu, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota, .Rho, .Omega],
    [.Delta, .Epsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Tau, .Iota, .Sigma, .Chi, .Upsilon, .Sigma, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Kappa, .Phi, .Upsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Alpha],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Alpha, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon]
  ]
theorem v2_167_pair : verseCount .Greek v2_167 = 120 ∧ verseTotal .Greek v2_167 = 13390 := ⟨rfl, rfl⟩

/-- Luke 21:37 (Pym 86, 10624). -/
def v2_168 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omega, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Nu, .Upsilon, .Kappa, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Eta, .Upsilon, .Lambda, .Iota, .Zeta, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Iota, .Omega, .Nu]
  ]
theorem v2_168_pair : verseCount .Greek v2_168 = 86 ∧ verseTotal .Greek v2_168 = 10624 := ⟨rfl, rfl⟩

/-- Luke 21:38 (Pym 48, 6832). -/
def v2_169 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Lambda, .Alpha, .Omicron, .SigmaFinal],
    [.Omega, .Rho, .Theta, .Rho, .Iota, .Zeta, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_169_pair : verseCount .Greek v2_169 = 48 ∧ verseTotal .Greek v2_169 = 6832 := ⟨rfl, rfl⟩

/-- Luke 22:1 (Pym 38, 4135). -/
def v2_170 : VerseOf .Greek := [
    [.Eta, .Gamma, .Gamma, .Iota, .Zeta, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Eta],
    [.Epsilon, .Omicron, .Rho, .Tau, .Eta],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Zeta, .Upsilon, .Mu, .Omega, .Nu],
    [.Eta],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Eta],
    [.Pi, .Alpha, .Sigma, .Chi, .Alpha]
  ]
theorem v2_170_pair : verseCount .Greek v2_170 = 38 ∧ verseTotal .Greek v2_170 = 4135 := ⟨rfl, rfl⟩

/-- Luke 22:2 (Pym 73, 8352). -/
def v2_171 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Omega, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Lambda, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Phi, .Omicron, .Beta, .Omicron, .Upsilon, .Nu, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu]
  ]
theorem v2_171_pair : verseCount .Greek v2_171 = 73 ∧ verseTotal .Greek v2_171 = 8352 := ⟨rfl, rfl⟩

/-- Luke 22:3 (Pym 74, 8314). -/
def v2_172 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Iota, .Sigma, .Kappa, .Alpha, .Rho, .Iota, .Omega, .Tau, .Eta, .Nu],
    [.Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Iota, .Theta, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omega, .Nu],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha]
  ]
theorem v2_172_pair : verseCount .Greek v2_172 = 74 ∧ verseTotal .Greek v2_172 = 8314 := ⟨rfl, rfl⟩

/-- Luke 22:4 (Pym 71, 9507). -/
def v2_173 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v2_173_pair : verseCount .Greek v2_173 = 71 ∧ verseTotal .Greek v2_173 = 9507 := ⟨rfl, rfl⟩

/-- Luke 22:5 (Pym 41, 4886). -/
def v2_174 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Chi, .Alpha, .Rho, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Theta, .Epsilon, .Nu, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota]
  ]
theorem v2_174_pair : verseCount .Greek v2_174 = 41 ∧ verseTotal .Greek v2_174 = 4886 := ⟨rfl, rfl⟩

/-- Luke 22:6 (Pym 66, 7200). -/
def v2_175 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Omega, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Zeta, .Eta, .Tau, .Epsilon, .Iota],
    [.Epsilon, .Upsilon, .Kappa, .Alpha, .Iota, .Rho, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Tau, .Epsilon, .Rho],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v2_175_pair : verseCount .Greek v2_175 = 66 ∧ verseTotal .Greek v2_175 = 7200 := ⟨rfl, rfl⟩

/-- Luke 22:7 (Pym 41, 4639). -/
def v2_176 : VerseOf .Greek := [
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Zeta, .Upsilon, .Mu, .Omega, .Nu],
    [.Eta],
    [.Epsilon, .Delta, .Epsilon, .Iota],
    [.Theta, .Upsilon, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Sigma, .Chi, .Alpha]
  ]
theorem v2_176_pair : verseCount .Greek v2_176 = 41 ∧ verseTotal .Greek v2_176 = 4639 := ⟨rfl, rfl⟩

/-- Luke 22:8 (Pym 76, 8243). -/
def v2_177 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Epsilon, .Iota, .Pi, .Omega, .Nu],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Eta, .Mu, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Sigma, .Chi, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Phi, .Alpha, .Gamma, .Omega, .Mu, .Epsilon, .Nu]
  ]
theorem v2_177_pair : verseCount .Greek v2_177 = 76 ∧ verseTotal .Greek v2_177 = 8243 := ⟨rfl, rfl⟩

/-- Luke 22:9 (Pym 33, 4066). -/
def v2_178 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Omega, .Mu, .Epsilon, .Nu]
  ]
theorem v2_178_pair : verseCount .Greek v2_178 = 33 ∧ verseTotal .Greek v2_178 = 4066 := ⟨rfl, rfl⟩

/-- Luke 22:10 (Pym 133, 15800). -/
def v2_179 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Nu, .Tau, .Eta, .Sigma, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Kappa, .Epsilon, .Rho, .Alpha, .Mu, .Iota, .Omicron, .Nu],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Tau, .Alpha, .Zeta, .Omega, .Nu],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Epsilon, .Iota, .Sigma, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v2_179_pair : verseCount .Greek v2_179 = 133 ∧ verseTotal .Greek v2_179 = 15800 := ⟨rfl, rfl⟩

/-- Luke 22:11 (Pym 100, 12823). -/
def v2_180 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Omega],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Epsilon, .Sigma, .Pi, .Omicron, .Tau, .Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Omicron],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Upsilon, .Mu, .Alpha],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Sigma, .Chi, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Phi, .Alpha, .Gamma, .Omega]
  ]
theorem v2_180_pair : verseCount .Greek v2_180 = 100 ∧ verseTotal .Greek v2_180 = 12823 := ⟨rfl, rfl⟩

/-- Luke 22:12 (Pym 54, 3797). -/
def v2_181 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Delta, .Epsilon, .Iota, .Xi, .Epsilon, .Iota],
    [.Alpha, .Nu, .Alpha, .Gamma, .Alpha, .Iota, .Omicron, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Rho, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Alpha, .Tau, .Epsilon]
  ]
theorem v2_181_pair : verseCount .Greek v2_181 = 54 ∧ verseTotal .Greek v2_181 = 3797 := ⟨rfl, rfl⟩

/-- Luke 22:13 (Pym 54, 5516). -/
def v2_182 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Rho, .Eta, .Kappa, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Sigma, .Chi, .Alpha]
  ]
theorem v2_182_pair : verseCount .Greek v2_182 = 54 ∧ verseTotal .Greek v2_182 = 5516 := ⟨rfl, rfl⟩

/-- Luke 22:14 (Pym 46, 5242). -/
def v2_183 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Eta],
    [.Omega, .Rho, .Alpha],
    [.Alpha, .Nu, .Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v2_183_pair : verseCount .Greek v2_183 = 46 ∧ verseTotal .Greek v2_183 = 5242 := ⟨rfl, rfl⟩

/-- Luke 22:15 (Pym 74, 8830). -/
def v2_184 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha],
    [.Epsilon, .Pi, .Epsilon, .Theta, .Upsilon, .Mu, .Eta, .Sigma, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Sigma, .Chi, .Alpha],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Mu, .Epsilon, .Theta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Rho, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon],
    [.Pi, .Alpha, .Theta, .Epsilon, .Iota, .Nu]
  ]
theorem v2_184_pair : verseCount .Greek v2_184 = 74 ∧ verseTotal .Greek v2_184 = 8830 := ⟨rfl, rfl⟩

/-- Luke 22:16 (Pym 59, 9171). -/
def v2_185 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Phi, .Alpha, .Gamma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Tau, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v2_185_pair : verseCount .Greek v2_185 = 59 ∧ verseTotal .Greek v2_185 = 9171 := ⟨rfl, rfl⟩

/-- Luke 22:17 (Pym 72, 7110). -/
def v2_186 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha, .Mu, .Epsilon, .Rho, .Iota, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v2_186_pair : verseCount .Greek v2_186 = 72 ∧ verseTotal .Greek v2_186 = 7110 := ⟨rfl, rfl⟩

/-- Luke 22:18 (Pym 77, 10051). -/
def v2_187 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Pi, .Iota, .Omega],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Upsilon, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Nu, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omicron, .Upsilon],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Theta, .Eta]
  ]
theorem v2_187_pair : verseCount .Greek v2_187 = 77 ∧ verseTotal .Greek v2_187 = 10051 := ⟨rfl, rfl⟩

/-- Luke 22:19 (Pym 121, 15435). -/
def v2_188 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Lambda, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Delta, .Iota, .Delta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Mu, .Eta, .Nu],
    [.Alpha, .Nu, .Alpha, .Mu, .Nu, .Eta, .Sigma, .Iota, .Nu]
  ]
theorem v2_188_pair : verseCount .Greek v2_188 = 121 ∧ verseTotal .Greek v2_188 = 15435 := ⟨rfl, rfl⟩

/-- Luke 22:20 (Pym 103, 13799). -/
def v2_189 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Omicron, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Omega, .Sigma, .Alpha, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Delta, .Epsilon, .Iota, .Pi, .Nu, .Eta, .Sigma, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Pi, .Omicron, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Eta],
    [.Kappa, .Alpha, .Iota, .Nu, .Eta],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Kappa, .Chi, .Upsilon, .Nu, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu]
  ]
theorem v2_189_pair : verseCount .Greek v2_189 = 103 ∧ verseTotal .Greek v2_189 = 13799 := ⟨rfl, rfl⟩

/-- Luke 22:21 (Pym 51, 5244). -/
def v2_190 : VerseOf .Greek := [
    [.Pi, .Lambda, .Eta, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Eta],
    [.Chi, .Epsilon, .Iota, .Rho],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Iota, .Delta, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Tau, .Rho, .Alpha, .Pi, .Epsilon, .Zeta, .Eta, .SigmaFinal]
  ]
theorem v2_190_pair : verseCount .Greek v2_190 = 51 ∧ verseTotal .Greek v2_190 = 5244 := ⟨rfl, rfl⟩

/-- Luke 22:22 (Pym 84, 12037). -/
def v2_191 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Omega, .Rho, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Lambda, .Eta, .Nu],
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omega],
    [.Delta, .Iota],
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Iota, .Delta, .Omicron, .Tau, .Alpha, .Iota]
  ]
theorem v2_191_pair : verseCount .Greek v2_191 = 84 ∧ verseTotal .Greek v2_191 = 12037 := ⟨rfl, rfl⟩

/-- Luke 22:23 (Pym 72, 9639). -/
def v2_192 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Eta, .Rho, .Xi, .Alpha, .Nu, .Tau, .Omicron],
    [.Sigma, .Upsilon, .Zeta, .Eta, .Tau, .Epsilon, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Alpha],
    [.Epsilon, .Iota, .Eta],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omega, .Nu],
    [.Pi, .Rho, .Alpha, .Sigma, .Sigma, .Epsilon, .Iota, .Nu]
  ]
theorem v2_192_pair : verseCount .Greek v2_192 = 72 ∧ verseTotal .Greek v2_192 = 9639 := ⟨rfl, rfl⟩

/-- Luke 22:24 (Pym 56, 5748). -/
def v2_193 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Iota, .Lambda, .Omicron, .Nu, .Epsilon, .Iota, .Kappa, .Iota, .Alpha],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omega, .Nu]
  ]
theorem v2_193_pair : verseCount .Greek v2_193 = 56 ∧ verseTotal .Greek v2_193 = 5748 := ⟨rfl, rfl⟩

/-- Luke 22:25 (Pym 89, 11779). -/
def v2_194 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Upsilon, .Epsilon, .Rho, .Gamma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v2_194_pair : verseCount .Greek v2_194 = 89 ∧ verseTotal .Greek v2_194 = 11779 := ⟨rfl, rfl⟩

/-- Luke 22:26 (Pym 73, 11801). -/
def v2_195 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Chi],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Omega],
    [.Omega, .SigmaFinal],
    [.Omicron],
    [.Nu, .Epsilon, .Omega, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Eta, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Omicron],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omega, .Nu]
  ]
theorem v2_195_pair : verseCount .Greek v2_195 = 73 ∧ verseTotal .Greek v2_195 = 11801 := ⟨rfl, rfl⟩

/-- Luke 22:27 (Pym 80, 10080). -/
def v2_196 : VerseOf .Greek := [
    [.Tau, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omega, .Nu],
    [.Omicron],
    [.Alpha, .Nu, .Alpha, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Eta],
    [.Omicron],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omega, .Nu],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Omicron],
    [.Alpha, .Nu, .Alpha, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omega],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Omega, .SigmaFinal],
    [.Omicron],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omega, .Nu]
  ]
theorem v2_196_pair : verseCount .Greek v2_196 = 80 ∧ verseTotal .Greek v2_196 = 10080 := ⟨rfl, rfl⟩

/-- Luke 22:28 (Pym 53, 4733). -/
def v2_197 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Omicron, .Iota],
    [.Delta, .Iota, .Alpha, .Mu, .Epsilon, .Mu, .Epsilon, .Nu, .Eta, .Kappa, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v2_197_pair : verseCount .Greek v2_197 = 53 ∧ verseTotal .Greek v2_197 = 4733 := ⟨rfl, rfl⟩

/-- Luke 22:29 (Pym 51, 4645). -/
def v2_198 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Delta, .Iota, .Alpha, .Tau, .Iota, .Theta, .Epsilon, .Mu, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Theta, .Epsilon, .Tau, .Omicron],
    [.Mu, .Omicron, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Mu, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v2_198_pair : verseCount .Greek v2_198 = 51 ∧ verseTotal .Greek v2_198 = 4645 := ⟨rfl, rfl⟩

/-- Luke 22:30 (Pym 103, 10070). -/
def v2_199 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Sigma, .Theta, .Eta, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Nu, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Tau, .Rho, .Alpha, .Pi, .Epsilon, .Zeta, .Eta, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Eta, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Theta, .Rho, .Omicron, .Nu, .Omega, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Phi, .Upsilon, .Lambda, .Alpha, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda]
  ]
theorem v2_199_pair : verseCount .Greek v2_199 = 103 ∧ verseTotal .Greek v2_199 = 10070 := ⟨rfl, rfl⟩

/-- Luke 22:31 (Pym 56, 8402). -/
def v2_200 : VerseOf .Greek := [
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Omicron],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Tau, .Eta, .Sigma, .Alpha, .Tau, .Omicron],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Iota, .Nu, .Iota, .Alpha, .Sigma, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Iota, .Tau, .Omicron, .Nu]
  ]
theorem v2_200_pair : verseCount .Greek v2_200 = 56 ∧ verseTotal .Greek v2_200 = 8402 := ⟨rfl, rfl⟩

/-- Luke 22:32 (Pym 82, 9986). -/
def v2_201 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Epsilon, .Delta, .Epsilon, .Eta, .Theta, .Eta, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Epsilon, .Kappa, .Lambda, .Iota, .Pi, .Eta],
    [.Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .SigmaFinal],
    [.Sigma, .Tau, .Eta, .Rho, .Iota, .Sigma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v2_201_pair : verseCount .Greek v2_201 = 82 ∧ verseTotal .Greek v2_201 = 9986 := ⟨rfl, rfl⟩

/-- Luke 22:33 (Pym 71, 6903). -/
def v2_202 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v2_202_pair : verseCount .Greek v2_202 = 71 ∧ verseTotal .Greek v2_202 = 6903 := ⟨rfl, rfl⟩

/-- Luke 22:34 (Pym 67, 7802). -/
def v2_203 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Pi, .Epsilon, .Tau, .Rho, .Epsilon],
    [.Omicron, .Upsilon],
    [.Phi, .Omega, .Nu, .Eta, .Sigma, .Epsilon, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Lambda, .Epsilon, .Kappa, .Tau, .Omega, .Rho],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Rho, .Iota, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Alpha, .Pi, .Alpha, .Rho, .Nu, .Eta, .Sigma, .Eta],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu, .Alpha, .Iota]
  ]
theorem v2_203_pair : verseCount .Greek v2_203 = 67 ∧ verseTotal .Greek v2_203 = 7802 := ⟨rfl, rfl⟩

/-- Luke 22:35 (Pym 98, 9550). -/
def v2_204 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Tau, .Epsilon, .Rho],
    [.Beta, .Alpha, .Lambda, .Lambda, .Alpha, .Nu, .Tau, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Eta, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron, .Delta, .Eta, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Mu, .Eta],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Theta, .Epsilon, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v2_204_pair : verseCount .Greek v2_204 = 98 ∧ verseTotal .Greek v2_204 = 9550 := ⟨rfl, rfl⟩

/-- Luke 22:36 (Pym 106, 14588). -/
def v2_205 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Nu, .Upsilon, .Nu],
    [.Omicron],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Beta, .Alpha, .Lambda, .Lambda, .Alpha, .Nu, .Tau, .Iota, .Omicron, .Nu],
    [.Alpha, .Rho, .Alpha, .Tau, .Omega],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Eta, .Rho, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Pi, .Omega, .Lambda, .Eta, .Sigma, .Alpha, .Tau, .Omega],
    [.Tau, .Omicron],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha, .Sigma, .Alpha, .Tau, .Omega],
    [.Mu, .Alpha, .Chi, .Alpha, .Iota, .Rho, .Alpha, .Nu]
  ]
theorem v2_205_pair : verseCount .Greek v2_205 = 106 ∧ verseTotal .Greek v2_205 = 14588 := ⟨rfl, rfl⟩

/-- Luke 22:37 (Pym 99, 9049). -/
def v2_206 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Delta, .Epsilon, .Iota],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Alpha, .Nu, .Omicron, .Mu, .Omega, .Nu],
    [.Epsilon, .Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Iota]
  ]
theorem v2_206_pair : verseCount .Greek v2_206 = 99 ∧ verseTotal .Greek v2_206 = 9049 := ⟨rfl, rfl⟩

/-- Luke 22:38 (Pym 57, 5276). -/
def v2_207 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Chi, .Alpha, .Iota, .Rho, .Alpha, .Iota],
    [.Omega, .Delta, .Epsilon],
    [.Delta, .Upsilon, .Omicron],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Kappa, .Alpha, .Nu, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v2_207_pair : verseCount .Greek v2_207 = 57 ∧ verseTotal .Greek v2_207 = 5276 := ⟨rfl, rfl⟩

/-- Luke 22:39 (Pym 75, 8570). -/
def v2_208 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Epsilon, .Theta, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Iota, .Omega, .Nu],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v2_208_pair : verseCount .Greek v2_208 = 75 ∧ verseTotal .Greek v2_208 = 8570 := ⟨rfl, rfl⟩

/-- Luke 22:40 (Pym 67, 6235). -/
def v2_209 : VerseOf .Greek := [
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Mu, .Omicron, .Nu]
  ]
theorem v2_209_pair : verseCount .Greek v2_209 = 67 ∧ verseTotal .Greek v2_209 = 6235 := ⟨rfl, rfl⟩

/-- Luke 22:41 (Pym 63, 7726). -/
def v2_210 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Pi, .Alpha, .Sigma, .Theta, .Eta],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omega, .Sigma, .Epsilon, .Iota],
    [.Lambda, .Iota, .Theta, .Omicron, .Upsilon],
    [.Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Gamma, .Omicron, .Nu, .Alpha, .Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Upsilon, .Chi, .Epsilon, .Tau, .Omicron]
  ]
theorem v2_210_pair : verseCount .Greek v2_210 = 63 ∧ verseTotal .Greek v2_210 = 7726 := ⟨rfl, rfl⟩

/-- Luke 22:42 (Pym 81, 7987). -/
def v2_211 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho],
    [.Epsilon, .Iota],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Nu, .Epsilon, .Gamma, .Kappa, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Pi, .Omicron, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Alpha, .Pi],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Eta, .Nu],
    [.Mu, .Eta],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron],
    [.Sigma, .Omicron, .Nu],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Omega]
  ]
theorem v2_211_pair : verseCount .Greek v2_211 = 81 ∧ verseTotal .Greek v2_211 = 7987 := ⟨rfl, rfl⟩

/-- Luke 22:43 (Pym 39, 7247). -/
def v2_212 : VerseOf .Greek := [
    [.Omega, .Phi, .Theta, .Eta],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Pi],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Iota, .Sigma, .Chi, .Upsilon, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v2_212_pair : verseCount .Greek v2_212 = 39 ∧ verseTotal .Greek v2_212 = 7247 := ⟨rfl, rfl⟩

/-- Luke 22:44 (Pym 103, 10673). -/
def v2_213 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Omega, .Nu, .Iota, .Alpha],
    [.Epsilon, .Kappa, .Tau, .Epsilon, .Nu, .Epsilon, .Sigma, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Upsilon, .Chi, .Epsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Omicron],
    [.Iota, .Delta, .Rho, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omega, .Sigma, .Epsilon, .Iota],
    [.Theta, .Rho, .Omicron, .Mu, .Beta, .Omicron, .Iota],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu]
  ]
theorem v2_213_pair : verseCount .Greek v2_213 = 103 ∧ verseTotal .Greek v2_213 = 10673 := ⟨rfl, rfl⟩

/-- Luke 22:45 (Pym 78, 10992). -/
def v2_214 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Eta, .SigmaFinal],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Nu],
    [.Kappa, .Omicron, .Iota, .Mu, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Lambda, .Upsilon, .Pi, .Eta, .SigmaFinal]
  ]
theorem v2_214_pair : verseCount .Greek v2_214 = 78 ∧ verseTotal .Greek v2_214 = 10992 := ⟨rfl, rfl⟩

/-- Luke 22:46 (Pym 72, 6455). -/
def v2_215 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Iota],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Upsilon, .Delta, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Mu, .Omicron, .Nu]
  ]
theorem v2_215_pair : verseCount .Greek v2_215 = 72 ∧ verseTotal .Greek v2_215 = 6455 := ⟨rfl, rfl⟩

/-- Luke 22:47 (Pym 101, 13931). -/
def v2_216 : VerseOf .Greek := [
    [.Epsilon, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Pi, .Rho, .Omicron, .Eta, .Rho, .Chi, .Epsilon, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Gamma, .Gamma, .Iota, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Phi, .Iota, .Lambda, .Eta, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v2_216_pair : verseCount .Greek v2_216 = 101 ∧ verseTotal .Greek v2_216 = 13931 := ⟨rfl, rfl⟩

/-- Luke 22:48 (Pym 57, 8362). -/
def v2_217 : VerseOf .Greek := [
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha],
    [.Phi, .Iota, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Iota, .Delta, .Omega, .SigmaFinal]
  ]
theorem v2_217_pair : verseCount .Greek v2_217 = 57 ∧ verseTotal .Greek v2_217 = 8362 := ⟨rfl, rfl⟩

/-- Luke 22:49 (Pym 60, 4722). -/
def v2_218 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Sigma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Epsilon, .Iota],
    [.Pi, .Alpha, .Tau, .Alpha, .Xi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Mu, .Alpha, .Chi, .Alpha, .Iota, .Rho, .Eta]
  ]
theorem v2_218_pair : verseCount .Greek v2_218 = 60 ∧ verseTotal .Greek v2_218 = 4722 := ⟨rfl, rfl⟩

/-- Luke 22:50 (Pym 73, 9921). -/
def v2_219 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Alpha, .Tau, .Alpha, .Xi, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Delta, .Epsilon, .Xi, .Iota, .Omicron, .Nu]
  ]
theorem v2_219_pair : verseCount .Greek v2_219 = 73 ∧ verseTotal .Greek v2_219 = 9921 := ⟨rfl, rfl⟩

/-- Luke 22:51 (Pym 67, 9329). -/
def v2_220 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Psi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Omega, .Tau, .Iota, .Omicron, .Upsilon],
    [.Iota, .Alpha, .Sigma, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v2_220_pair : verseCount .Greek v2_220 = 67 ∧ verseTotal .Greek v2_220 = 9329 := ⟨rfl, rfl⟩

/-- Luke 22:52 (Pym 126, 15768). -/
def v2_221 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Lambda, .Eta, .Sigma, .Tau, .Eta, .Nu],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Alpha, .Tau, .Epsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Mu, .Alpha, .Chi, .Alpha, .Iota, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Xi, .Upsilon, .Lambda, .Omega, .Nu]
  ]
theorem v2_221_pair : verseCount .Greek v2_221 = 126 ∧ verseTotal .Greek v2_221 = 15768 := ⟨rfl, rfl⟩

/-- Luke 22:53 (Pym 100, 13980). -/
def v2_222 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Theta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Xi, .Epsilon, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .Tau, .Epsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi],
    [.Epsilon, .Mu, .Epsilon],
    [.Alpha, .Lambda, .Lambda],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Eta],
    [.Omega, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Kappa, .Omicron, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v2_222_pair : verseCount .Greek v2_222 = 100 ∧ verseTotal .Greek v2_222 = 13980 := ⟨rfl, rfl⟩

/-- Luke 22:54 (Pym 86, 7710). -/
def v2_223 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Lambda, .Lambda, .Alpha, .Beta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Omega, .SigmaFinal],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Epsilon, .Nu]
  ]
theorem v2_223_pair : verseCount .Greek v2_223 = 86 ∧ verseTotal .Greek v2_223 = 7710 := ⟨rfl, rfl⟩

/-- Luke 22:55 (Pym 70, 10312). -/
def v2_224 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota, .Alpha, .Psi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Upsilon, .Rho],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Lambda, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Alpha, .Theta, .Iota, .Sigma, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Eta, .Tau, .Omicron],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Sigma, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v2_224_pair : verseCount .Greek v2_224 = 70 ∧ verseTotal .Greek v2_224 = 10312 := ⟨rfl, rfl⟩

/-- Luke 22:56 (Pym 80, 10661). -/
def v2_225 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Sigma, .Kappa, .Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Phi, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Tau, .Epsilon, .Nu, .Iota, .Sigma, .Alpha, .Sigma, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Eta, .Nu]
  ]
theorem v2_225_pair : verseCount .Greek v2_225 = 80 ∧ verseTotal .Greek v2_225 = 10661 := ⟨rfl, rfl⟩

/-- Luke 22:57 (Pym 33, 3564). -/
def v2_226 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Eta, .Rho, .Nu, .Eta, .Sigma, .Alpha, .Tau, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota]
  ]
theorem v2_226_pair : verseCount .Greek v2_226 = 33 ∧ verseTotal .Greek v2_226 = 3564 := ⟨rfl, rfl⟩

/-- Luke 22:58 (Pym 70, 9567). -/
def v2_227 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Beta, .Rho, .Alpha, .Chi, .Upsilon],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Iota, .Delta, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Phi, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Phi, .Eta],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Mu, .Iota]
  ]
theorem v2_227_pair : verseCount .Greek v2_227 = 70 ∧ verseTotal .Greek v2_227 = 9567 := ⟨rfl, rfl⟩

/-- Luke 22:59 (Pym 97, 10816). -/
def v2_228 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Omega, .Sigma, .Epsilon, .Iota],
    [.Omega, .Rho, .Alpha, .SigmaFinal],
    [.Mu, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Iota, .Sigma, .Chi, .Upsilon, .Rho, .Iota, .Zeta, .Epsilon, .Tau, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v2_228_pair : verseCount .Greek v2_228 = 97 ∧ verseTotal .Greek v2_228 = 10816 := ⟨rfl, rfl⟩

/-- Luke 22:60 (Pym 79, 9400). -/
def v2_229 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Omicron],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Chi, .Rho, .Eta, .Mu, .Alpha],
    [.Epsilon, .Tau, .Iota],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Phi, .Omega, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Epsilon, .Kappa, .Tau, .Omega, .Rho]
  ]
theorem v2_229_pair : verseCount .Greek v2_229 = 79 ∧ verseTotal .Greek v2_229 = 9400 := ⟨rfl, rfl⟩

/-- Luke 22:61 (Pym 124, 17166). -/
def v2_230 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Rho, .Alpha, .Phi, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu, .Epsilon, .Beta, .Lambda, .Epsilon, .Psi, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Epsilon, .Tau, .Rho, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Mu, .Nu, .Eta, .Sigma, .Theta, .Eta],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Rho, .Iota, .Nu],
    [.Alpha, .Lambda, .Epsilon, .Kappa, .Tau, .Omicron, .Rho, .Alpha],
    [.Phi, .Omega, .Nu, .Eta, .Sigma, .Alpha, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Pi, .Alpha, .Rho, .Nu, .Eta, .Sigma, .Eta],
    [.Mu, .Epsilon],
    [.Tau, .Rho, .Iota, .SigmaFinal]
  ]
theorem v2_230_pair : verseCount .Greek v2_230 = 124 ∧ verseTotal .Greek v2_230 = 17166 := ⟨rfl, rfl⟩

/-- Luke 22:62 (Pym 27, 3776). -/
def v2_231 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Xi, .Omega],
    [.Epsilon, .Kappa, .Lambda, .Alpha, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Pi, .Iota, .Kappa, .Rho, .Omega, .SigmaFinal]
  ]
theorem v2_231_pair : verseCount .Greek v2_231 = 27 ∧ verseTotal .Greek v2_231 = 3776 := ⟨rfl, rfl⟩

/-- Luke 22:63 (Pym 49, 5765). -/
def v2_232 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu, .Epsilon, .Pi, .Alpha, .Iota, .Zeta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Epsilon, .Rho, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v2_232_pair : verseCount .Greek v2_232 = 49 ∧ verseTotal .Greek v2_232 = 5765 := ⟨rfl, rfl⟩

/-- Luke 22:64 (Pym 66, 9185). -/
def v2_233 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Kappa, .Alpha, .Lambda, .Upsilon, .Psi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Sigma, .Epsilon]
  ]
theorem v2_233_pair : verseCount .Greek v2_233 = 66 ∧ verseTotal .Greek v2_233 = 9185 := ⟨rfl, rfl⟩

/-- Luke 22:65 (Pym 40, 3658). -/
def v2_234 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v2_234_pair : verseCount .Greek v2_234 = 40 ∧ verseTotal .Greek v2_234 = 3658 := ⟨rfl, rfl⟩

/-- Luke 22:66 (Pym 104, 12021). -/
def v2_235 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Sigma, .Upsilon, .Nu, .Eta, .Chi, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Delta, .Rho, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v2_235_pair : verseCount .Greek v2_235 = 104 ∧ verseTotal .Greek v2_235 = 12021 := ⟨rfl, rfl⟩

/-- Luke 22:67 (Pym 69, 7783). -/
def v2_236 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Sigma, .Upsilon],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota, .Pi, .Omega],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Eta, .Tau, .Epsilon]
  ]
theorem v2_236_pair : verseCount .Greek v2_236 = 69 ∧ verseTotal .Greek v2_236 = 7783 := ⟨rfl, rfl⟩

/-- Luke 22:68 (Pym 26, 3399). -/
def v2_237 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Rho, .Omega, .Tau, .Eta, .Sigma, .Omega],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Eta, .Tau, .Epsilon]
  ]
theorem v2_237_pair : verseCount .Greek v2_237 = 26 ∧ verseTotal .Greek v2_237 = 3399 := ⟨rfl, rfl⟩

/-- Luke 22:69 (Pym 67, 9595). -/
def v2_238 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Upsilon, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Delta, .Epsilon, .Xi, .Iota, .Omega, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v2_238_pair : verseCount .Greek v2_238 = 67 ∧ verseTotal .Greek v2_238 = 9595 := ⟨rfl, rfl⟩

/-- Luke 22:70 (Pym 69, 8599). -/
def v2_239 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Upsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Phi, .Eta],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota]
  ]
theorem v2_239_pair : verseCount .Greek v2_239 = 69 ∧ verseTotal .Greek v2_239 = 8599 := ⟨rfl, rfl⟩

/-- Luke 22:71 (Pym 71, 8500). -/
def v2_240 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Tau, .Iota],
    [.Epsilon, .Tau, .Iota],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_240_pair : verseCount .Greek v2_240 = 71 ∧ verseTotal .Greek v2_240 = 8500 := ⟨rfl, rfl⟩

/-- Luke 23:1 (Pym 51, 5096). -/
def v2_241 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Nu],
    [.Alpha, .Pi, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Eta, .Theta, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .Nu]
  ]
theorem v2_241_pair : verseCount .Greek v2_241 = 51 ∧ verseTotal .Greek v2_241 = 5096 := ⟨rfl, rfl⟩

/-- Luke 23:2 (Pym 133, 14432). -/
def v2_242 : VerseOf .Greek := [
    [.Eta, .Rho, .Xi, .Alpha, .Nu, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Rho, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Rho, .Alpha, .Mu, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha, .Sigma, .Tau, .Rho, .Epsilon, .Phi, .Omicron, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Epsilon, .Theta, .Nu, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Omega, .Lambda, .Upsilon, .Omicron, .Nu, .Tau, .Alpha],
    [.Phi, .Omicron, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Iota],
    [.Delta, .Iota, .Delta, .Omicron, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Alpha],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota]
  ]
theorem v2_242_pair : verseCount .Greek v2_242 = 133 ∧ verseTotal .Greek v2_242 = 14432 := ⟨rfl, rfl⟩

/-- Luke 23:3 (Pym 80, 11429). -/
def v2_243 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Sigma, .Upsilon],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Phi, .Eta],
    [.Sigma, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v2_243_pair : verseCount .Greek v2_243 = 80 ∧ verseTotal .Greek v2_243 = 11429 := ⟨rfl, rfl⟩

/-- Luke 23:4 (Pym 79, 13112). -/
def v2_244 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Upsilon, .Rho, .Iota, .Sigma, .Kappa, .Omega],
    [.Alpha, .Iota, .Tau, .Iota, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega]
  ]
theorem v2_244_pair : verseCount .Greek v2_244 = 79 ∧ verseTotal .Greek v2_244 = 13112 := ⟨rfl, rfl⟩

/-- Luke 23:5 (Pym 97, 9348). -/
def v2_245 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Sigma, .Chi, .Upsilon, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Epsilon, .Iota, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omega, .Nu],
    [.Kappa, .Alpha, .Theta],
    [.Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Omega, .Delta, .Epsilon]
  ]
theorem v2_245_pair : verseCount .Greek v2_245 = 97 ∧ verseTotal .Greek v2_245 = 9348 := ⟨rfl, rfl⟩

/-- Luke 23:6 (Pym 51, 5463). -/
def v2_246 : VerseOf .Greek := [
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v2_246_pair : verseCount .Greek v2_246 = 51 ∧ verseTotal .Greek v2_246 = 5463 := ⟨rfl, rfl⟩

/-- Luke 23:7 (Pym 108, 12507). -/
def v2_247 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Eta, .Rho, .Omega, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Nu, .Epsilon, .Pi, .Epsilon, .Mu, .Psi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Rho, .Omega, .Delta, .Eta, .Nu],
    [.Omicron, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v2_247_pair : verseCount .Greek v2_247 = 108 ∧ verseTotal .Greek v2_247 = 12507 := ⟨rfl, rfl⟩

/-- Luke 23:8 (Pym 126, 13947). -/
def v2_248 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Eta, .Rho, .Omega, .Delta, .Eta, .SigmaFinal],
    [.Iota, .Delta, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Epsilon, .Chi, .Alpha, .Rho, .Eta],
    [.Lambda, .Iota, .Alpha, .Nu],
    [.Eta, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Xi],
    [.Iota, .Kappa, .Alpha, .Nu, .Omega, .Nu],
    [.Chi, .Rho, .Omicron, .Nu, .Omega, .Nu],
    [.Theta, .Epsilon, .Lambda, .Omega, .Nu],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Pi, .Iota, .Zeta, .Epsilon, .Nu],
    [.Tau, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Upsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Gamma, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu]
  ]
theorem v2_248_pair : verseCount .Greek v2_248 = 126 ∧ verseTotal .Greek v2_248 = 13947 := ⟨rfl, rfl⟩

/-- Luke 23:9 (Pym 55, 6570). -/
def v2_249 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Kappa, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Nu, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v2_249_pair : verseCount .Greek v2_249 = 55 ∧ verseTotal .Greek v2_249 = 6570 := ⟨rfl, rfl⟩

/-- Luke 23:10 (Pym 64, 7263). -/
def v2_250 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Upsilon, .Tau, .Omicron, .Nu, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_250_pair : verseCount .Greek v2_250 = 64 ∧ verseTotal .Greek v2_250 = 7263 := ⟨rfl, rfl⟩

/-- Luke 23:11 (Pym 107, 13476). -/
def v2_251 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Theta, .Epsilon, .Nu, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Eta, .Rho, .Omega, .Delta, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Epsilon, .Upsilon, .Mu, .Alpha, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Pi, .Alpha, .Iota, .Xi, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Beta, .Alpha, .Lambda, .Omega, .Nu],
    [.Epsilon, .Sigma, .Theta, .Eta, .Tau, .Alpha],
    [.Lambda, .Alpha, .Mu, .Pi, .Rho, .Alpha, .Nu],
    [.Alpha, .Nu, .Epsilon, .Pi, .Epsilon, .Mu, .Psi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omega]
  ]
theorem v2_251_pair : verseCount .Greek v2_251 = 107 ∧ verseTotal .Greek v2_251 = 13476 := ⟨rfl, rfl⟩

/-- Luke 23:12 (Pym 93, 10867). -/
def v2_252 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Nu, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Phi, .Iota, .Lambda, .Omicron, .Iota],
    [.Omicron],
    [.Tau, .Epsilon],
    [.Eta, .Rho, .Omega, .Delta, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Upsilon, .Pi, .Eta, .Rho, .Chi, .Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Nu],
    [.Epsilon, .Chi, .Theta, .Rho, .Alpha],
    [.Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v2_252_pair : verseCount .Greek v2_252 = 93 ∧ verseTotal .Greek v2_252 = 10867 := ⟨rfl, rfl⟩

/-- Luke 23:13 (Pym 61, 6851). -/
def v2_253 : VerseOf .Greek := [
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu]
  ]
theorem v2_253_pair : verseCount .Greek v2_253 = 61 ∧ verseTotal .Greek v2_253 = 6851 := ⟨rfl, rfl⟩

/-- Luke 23:14 (Pym 151, 22691). -/
def v2_254 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha, .Tau, .Epsilon],
    [.Mu, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omega, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Rho, .Epsilon, .Phi, .Omicron, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Alpha, .Iota, .Tau, .Iota, .Omicron, .Nu],
    [.Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_254_pair : verseCount .Greek v2_254 = 151 ∧ verseTotal .Greek v2_254 = 22691 := ⟨rfl, rfl⟩

/-- Luke 23:15 (Pym 82, 8836). -/
def v2_255 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Eta, .Rho, .Omega, .Delta, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Pi, .Epsilon, .Mu, .Psi, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Alpha, .Xi, .Iota, .Omicron, .Nu],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Epsilon, .Pi, .Rho, .Alpha, .Gamma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v2_255_pair : verseCount .Greek v2_255 = 82 ∧ verseTotal .Greek v2_255 = 8836 := ⟨rfl, rfl⟩

/-- Luke 23:16 (Pym 24, 3823). -/
def v2_256 : VerseOf .Greek := [
    [.Pi, .Alpha, .Iota, .Delta, .Epsilon, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Omega]
  ]
theorem v2_256_pair : verseCount .Greek v2_256 = 24 ∧ verseTotal .Greek v2_256 = 3823 := ⟨rfl, rfl⟩

/-- Luke 23:18 (Pym 63, 4138). -/
def v2_257 : VerseOf .Greek := [
    [.Alpha, .Nu, .Epsilon, .Kappa, .Rho, .Alpha, .Gamma, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Mu, .Pi, .Lambda, .Eta, .Theta, .Epsilon, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Iota, .Rho, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Eta, .Mu, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Beta, .Alpha, .Rho, .Alpha, .Beta, .Beta, .Alpha, .Nu]
  ]
theorem v2_257_pair : verseCount .Greek v2_257 = 63 ∧ verseTotal .Greek v2_257 = 4138 := ⟨rfl, rfl⟩

/-- Luke 23:19 (Pym 63, 5171). -/
def v2_258 : VerseOf .Greek := [
    [.Omicron, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Sigma, .Tau, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omicron, .Nu, .Omicron, .Nu],
    [.Beta, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta]
  ]
theorem v2_258_pair : verseCount .Greek v2_258 = 63 ∧ verseTotal .Greek v2_258 = 5171 := ⟨rfl, rfl⟩

/-- Luke 23:20 (Pym 49, 5853). -/
def v2_259 : VerseOf .Greek := [
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Phi, .Omega, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Theta, .Epsilon, .Lambda, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu]
  ]
theorem v2_259_pair : verseCount .Greek v2_259 = 49 ∧ verseTotal .Greek v2_259 = 5853 := ⟨rfl, rfl⟩

/-- Luke 23:21 (Pym 40, 6475). -/
def v2_260 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Epsilon, .Phi, .Omega, .Nu, .Omicron, .Upsilon, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v2_260_pair : verseCount .Greek v2_260 = 40 ∧ verseTotal .Greek v2_260 = 6475 := ⟨rfl, rfl⟩

/-- Luke 23:22 (Pym 100, 12728). -/
def v2_261 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Nu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Alpha, .Iota, .Tau, .Iota, .Omicron, .Nu],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Alpha, .Iota, .Delta, .Epsilon, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Omega]
  ]
theorem v2_261_pair : verseCount .Greek v2_261 = 100 ∧ verseTotal .Greek v2_261 = 12728 := ⟨rfl, rfl⟩

/-- Luke 23:23 (Pym 77, 10746). -/
def v2_262 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Tau, .Omicron],
    [.Phi, .Omega, .Nu, .Alpha, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Iota, .Tau, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Iota, .Sigma, .Chi, .Upsilon, .Omicron, .Nu],
    [.Alpha, .Iota],
    [.Phi, .Omega, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v2_262_pair : verseCount .Greek v2_262 = 77 ∧ verseTotal .Greek v2_262 = 10746 := ⟨rfl, rfl⟩

/-- Luke 23:24 (Pym 40, 3611). -/
def v2_263 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Nu, .Epsilon, .Nu],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Iota, .Tau, .Eta, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v2_263_pair : verseCount .Greek v2_263 = 40 ∧ verseTotal .Greek v2_263 = 3611 := ⟨rfl, rfl⟩

/-- Luke 23:25 (Pym 94, 10837). -/
def v2_264 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Lambda, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Sigma, .Tau, .Alpha, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omicron, .Nu, .Omicron, .Nu],
    [.Beta, .Epsilon, .Beta, .Lambda, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta, .Nu],
    [.Omicron, .Nu],
    [.Eta, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Omicron],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v2_264_pair : verseCount .Greek v2_264 = 94 ∧ verseTotal .Greek v2_264 = 10837 := ⟨rfl, rfl⟩

/-- Luke 23:26 (Pym 108, 12029). -/
def v2_265 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Alpha, .Pi, .Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Lambda, .Alpha, .Beta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Alpha],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Kappa, .Upsilon, .Rho, .Eta, .Nu, .Alpha, .Iota, .Omicron, .Nu],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Gamma, .Rho, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Epsilon, .Theta, .Eta, .Kappa, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omicron, .Nu],
    [.Phi, .Epsilon, .Rho, .Epsilon, .Iota, .Nu],
    [.Omicron, .Pi, .Iota, .Sigma, .Theta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v2_265_pair : verseCount .Greek v2_265 = 108 ∧ verseTotal .Greek v2_265 = 12029 := ⟨rfl, rfl⟩

/-- Luke 23:27 (Pym 70, 8265). -/
def v2_266 : VerseOf .Greek := [
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Omicron, .Lambda, .Upsilon],
    [.Pi, .Lambda, .Eta, .Theta, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omega, .Nu],
    [.Alpha, .Iota],
    [.Epsilon, .Kappa, .Omicron, .Pi, .Tau, .Omicron, .Nu, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Rho, .Eta, .Nu, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v2_266_pair : verseCount .Greek v2_266 = 70 ∧ verseTotal .Greek v2_266 = 8265 := ⟨rfl, rfl⟩

/-- Luke 23:28 (Pym 100, 10270). -/
def v2_267 : VerseOf .Greek := [
    [.Sigma, .Tau, .Rho, .Alpha, .Phi, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Theta, .Upsilon, .Gamma, .Alpha, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Mu, .Eta],
    [.Kappa, .Lambda, .Alpha, .Iota, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Pi],
    [.Epsilon, .Mu, .Epsilon],
    [.Pi, .Lambda, .Eta, .Nu],
    [.Epsilon, .Phi],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Lambda, .Alpha, .Iota, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v2_267_pair : verseCount .Greek v2_267 = 100 ∧ verseTotal .Greek v2_267 = 10270 := ⟨rfl, rfl⟩

/-- Luke 23:29 (Pym 97, 7243). -/
def v2_268 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Sigma, .Tau, .Epsilon, .Iota, .Rho, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Kappa, .Omicron, .Iota, .Lambda, .Iota, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Sigma, .Tau, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Theta, .Rho, .Epsilon, .Psi, .Alpha, .Nu]
  ]
theorem v2_268_pair : verseCount .Greek v2_268 = 97 ∧ verseTotal .Greek v2_268 = 7243 := ⟨rfl, rfl⟩

/-- Luke 23:30 (Pym 66, 6853). -/
def v2_269 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Rho, .Xi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Rho, .Epsilon, .Sigma, .Iota, .Nu],
    [.Pi, .Epsilon, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Phi],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Beta, .Omicron, .Upsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Upsilon, .Psi, .Alpha, .Tau, .Epsilon],
    [.Eta, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v2_269_pair : verseCount .Greek v2_269 = 66 ∧ verseTotal .Greek v2_269 = 6853 := ⟨rfl, rfl⟩

/-- Luke 23:31 (Pym 47, 8845). -/
def v2_270 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Upsilon, .Gamma, .Rho, .Omega],
    [.Xi, .Upsilon, .Lambda, .Omega],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Xi, .Eta, .Rho, .Omega],
    [.Tau, .Iota],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v2_270_pair : verseCount .Greek v2_270 = 47 ∧ verseTotal .Greek v2_270 = 8845 := ⟨rfl, rfl⟩

/-- Luke 23:32 (Pym 47, 4595). -/
def v2_271 : VerseOf .Greek := [
    [.Eta, .Gamma, .Omicron, .Nu, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Upsilon, .Rho, .Gamma, .Omicron, .Iota],
    [.Delta, .Upsilon, .Omicron],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Nu, .Alpha, .Iota, .Rho, .Epsilon, .Theta, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v2_271_pair : verseCount .Greek v2_271 = 47 ∧ verseTotal .Greek v2_271 = 4595 := ⟨rfl, rfl⟩

/-- Luke 23:33 (Pym 106, 11247). -/
def v2_272 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Rho, .Alpha, .Nu, .Iota, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Upsilon, .Rho, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Nu],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Delta, .Epsilon, .Xi, .Iota, .Omega, .Nu],
    [.Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Xi],
    [.Alpha, .Rho, .Iota, .Sigma, .Tau, .Epsilon, .Rho, .Omega, .Nu]
  ]
theorem v2_272_pair : verseCount .Greek v2_272 = 106 ∧ verseTotal .Greek v2_272 = 11247 := ⟨rfl, rfl⟩

/-- Luke 23:34 (Pym 94, 8608). -/
def v2_273 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho],
    [.Alpha, .Phi, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Iota, .Delta, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Delta, .Iota, .Alpha, .Mu, .Epsilon, .Rho, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Alpha],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Beta, .Alpha, .Lambda, .Omicron, .Nu],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v2_273_pair : verseCount .Greek v2_273 = 94 ∧ verseTotal .Greek v2_273 = 8608 := ⟨rfl, rfl⟩

/-- Luke 23:35 (Pym 118, 16170). -/
def v2_274 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Iota],
    [.Omicron],
    [.Lambda, .Alpha, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Omega, .Rho, .Omega, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Mu, .Upsilon, .Kappa, .Tau, .Eta, .Rho, .Iota, .Zeta, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Omega, .Sigma, .Epsilon, .Nu],
    [.Sigma, .Omega, .Sigma, .Alpha, .Tau, .Omega],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Kappa, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v2_274_pair : verseCount .Greek v2_274 = 118 ∧ verseTotal .Greek v2_274 = 16170 := ⟨rfl, rfl⟩

/-- Luke 23:36 (Pym 63, 8886). -/
def v2_275 : VerseOf .Greek := [
    [.Epsilon, .Nu, .Epsilon, .Pi, .Alpha, .Iota, .Xi, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Iota, .Omega, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Omicron, .Xi, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Phi, .Epsilon, .Rho, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v2_275_pair : verseCount .Greek v2_275 = 63 ∧ verseTotal .Greek v2_275 = 8886 := ⟨rfl, rfl⟩

/-- Luke 23:37 (Pym 49, 7083). -/
def v2_276 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Sigma, .Upsilon],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Sigma, .Omega, .Sigma, .Omicron, .Nu],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v2_276_pair : verseCount .Greek v2_276 = 49 ∧ verseTotal .Greek v2_276 = 7083 := ⟨rfl, rfl⟩

/-- Luke 23:38 (Pym 46, 6844). -/
def v2_277 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v2_277_pair : verseCount .Greek v2_277 = 46 ∧ verseTotal .Greek v2_277 = 6844 := ⟨rfl, rfl⟩

/-- Luke 23:39 (Pym 84, 12799). -/
def v2_278 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Rho, .Epsilon, .Mu, .Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Upsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Epsilon, .Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Sigma, .Upsilon],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Omega, .Sigma, .Omicron, .Nu],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v2_278_pair : verseCount .Greek v2_278 = 84 ∧ verseTotal .Greek v2_278 = 12799 := ⟨rfl, rfl⟩

/-- Luke 23:40 (Pym 71, 10318). -/
def v2_279 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Tau, .Iota, .Mu, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Phi, .Eta],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Phi, .Omicron, .Beta, .Eta],
    [.Sigma, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Rho, .Iota, .Mu, .Alpha, .Tau, .Iota],
    [.Epsilon, .Iota]
  ]
theorem v2_279_pair : verseCount .Greek v2_279 = 71 ∧ verseTotal .Greek v2_279 = 10318 := ⟨rfl, rfl⟩

/-- Luke 23:41 (Pym 74, 5692). -/
def v2_280 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .SigmaFinal],
    [.Alpha, .Xi, .Iota, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Omega, .Nu],
    [.Epsilon, .Pi, .Rho, .Alpha, .Xi, .Alpha, .Mu, .Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Omicron, .Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Alpha, .Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Epsilon, .Pi, .Rho, .Alpha, .Xi, .Epsilon, .Nu]
  ]
theorem v2_280_pair : verseCount .Greek v2_280 = 74 ∧ verseTotal .Greek v2_280 = 5692 := ⟨rfl, rfl⟩

/-- Luke 23:42 (Pym 49, 3917). -/
def v2_281 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Mu, .Nu, .Eta, .Sigma, .Theta, .Eta, .Tau, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Epsilon, .Lambda, .Theta, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v2_281_pair : verseCount .Greek v2_281 = 49 ∧ verseTotal .Greek v2_281 = 3917 := ⟨rfl, rfl⟩

/-- Luke 23:43 (Pym 53, 6801). -/
def v2_282 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Epsilon, .Iota, .Sigma, .Omega]
  ]
theorem v2_282_pair : verseCount .Greek v2_282 = 53 ∧ verseTotal .Greek v2_282 = 6801 := ⟨rfl, rfl⟩

/-- Luke 23:44 (Pym 60, 7439). -/
def v2_283 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Eta, .Delta, .Eta],
    [.Omega, .Sigma, .Epsilon, .Iota],
    [.Omega, .Rho, .Alpha],
    [.Epsilon, .Kappa, .Tau, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Kappa, .Omicron, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Phi],
    [.Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Omega, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Alpha, .Tau, .Eta, .SigmaFinal]
  ]
theorem v2_283_pair : verseCount .Greek v2_283 = 60 ∧ verseTotal .Greek v2_283 = 7439 := ⟨rfl, rfl⟩

/-- Luke 23:45 (Pym 52, 6139). -/
def v2_284 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Eta, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Lambda, .Iota, .Pi, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Chi, .Iota, .Sigma, .Theta, .Eta],
    [.Delta, .Epsilon],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Pi, .Epsilon, .Tau, .Alpha, .Sigma, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Alpha, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Nu]
  ]
theorem v2_284_pair : verseCount .Greek v2_284 = 52 ∧ verseTotal .Greek v2_284 = 6139 := ⟨rfl, rfl⟩

/-- Luke 23:46 (Pym 93, 11597). -/
def v2_285 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omega, .Nu, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Tau, .Iota, .Theta, .Epsilon, .Mu, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Omega, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Pi, .Nu, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu]
  ]
theorem v2_285_pair : verseCount .Greek v2_285 = 93 ∧ verseTotal .Greek v2_285 = 11597 := ⟨rfl, rfl⟩

/-- Luke 23:47 (Pym 78, 9168). -/
def v2_286 : VerseOf .Greek := [
    [.Iota, .Delta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu, .Tau, .Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Tau, .Omicron],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Delta, .Omicron, .Xi, .Alpha, .Zeta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Omicron, .Nu, .Tau, .Omega, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Eta, .Nu]
  ]
theorem v2_286_pair : verseCount .Greek v2_286 = 78 ∧ verseTotal .Greek v2_286 = 9168 := ⟨rfl, rfl⟩

/-- Luke 23:48 (Pym 98, 11583). -/
def v2_287 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Sigma, .Upsilon, .Mu, .Pi, .Alpha, .Rho, .Alpha, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Theta, .Epsilon, .Omega, .Rho, .Iota, .Alpha, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Theta, .Epsilon, .Omega, .Rho, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Alpha],
    [.Tau, .Upsilon, .Pi, .Tau, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha],
    [.Sigma, .Tau, .Eta, .Theta, .Eta],
    [.Upsilon, .Pi, .Epsilon, .Sigma, .Tau, .Rho, .Epsilon, .Phi, .Omicron, .Nu]
  ]
theorem v2_287_pair : verseCount .Greek v2_287 = 98 ∧ verseTotal .Greek v2_287 = 11583 := ⟨rfl, rfl⟩

/-- Luke 23:49 (Pym 98, 12054). -/
def v2_288 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Gamma, .Nu, .Omega, .Sigma, .Tau, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Epsilon, .SigmaFinal],
    [.Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Rho, .Omega, .Sigma, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha]
  ]
theorem v2_288_pair : verseCount .Greek v2_288 = 98 ∧ verseTotal .Greek v2_288 = 12054 := ⟨rfl, rfl⟩

/-- Luke 23:50 (Pym 59, 6968). -/
def v2_289 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Iota, .Omega, .Sigma, .Eta, .Phi],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omega, .Nu],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .SigmaFinal]
  ]
theorem v2_289_pair : verseCount .Greek v2_289 = 59 ∧ verseTotal .Greek v2_289 = 6968 := ⟨rfl, rfl⟩

/-- Luke 23:51 (Pym 112, 14005). -/
def v2_290 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Nu],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Alpha, .Tau, .Alpha, .Tau, .Epsilon, .Theta, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Eta],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Pi, .Rho, .Alpha, .Xi, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Alpha, .Rho, .Iota, .Mu, .Alpha, .Theta, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Delta, .Epsilon, .Chi, .Epsilon, .Tau, .Omicron],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v2_290_pair : verseCount .Greek v2_290 = 112 ∧ verseTotal .Greek v2_290 = 14005 := ⟨rfl, rfl⟩

/-- Luke 23:52 (Pym 43, 8461). -/
def v2_291 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Tau, .Omega],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omega],
    [.Eta, .Tau, .Eta, .Sigma, .Alpha, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v2_291_pair : verseCount .Greek v2_291 = 43 ∧ verseTotal .Greek v2_291 = 8461 := ⟨rfl, rfl⟩

/-- Luke 23:53 (Pym 86, 9532). -/
def v2_292 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Lambda, .Omega, .Nu],
    [.Epsilon, .Nu, .Epsilon, .Tau, .Upsilon, .Lambda, .Iota, .Xi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Sigma, .Iota, .Nu, .Delta, .Omicron, .Nu, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Eta, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Mu, .Nu, .Eta, .Mu, .Alpha, .Tau, .Iota],
    [.Lambda, .Alpha, .Xi, .Epsilon, .Upsilon, .Tau, .Omega],
    [.Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Pi, .Omega],
    [.Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v2_292_pair : verseCount .Greek v2_292 = 86 ∧ verseTotal .Greek v2_292 = 9532 := ⟨rfl, rfl⟩

/-- Luke 23:54 (Pym 40, 3580). -/
def v2_293 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Sigma, .Kappa, .Epsilon, .Upsilon, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Phi, .Omega, .Sigma, .Kappa, .Epsilon, .Nu]
  ]
theorem v2_293_pair : verseCount .Greek v2_293 = 40 ∧ verseTotal .Greek v2_293 = 3580 := ⟨rfl, rfl⟩

/-- Luke 23:55 (Pym 110, 11982). -/
def v2_294 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Sigma, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Iota],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Epsilon, .SigmaFinal],
    [.Alpha, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Upsilon, .Iota, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Theta, .Epsilon, .Alpha, .Sigma, .Alpha, .Nu, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Tau, .Epsilon, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_294_pair : verseCount .Greek v2_294 = 110 ∧ verseTotal .Greek v2_294 = 11982 := ⟨rfl, rfl⟩

/-- Luke 23:56 (Pym 75, 8346). -/
def v2_295 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Omicron, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Sigma, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Eta, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Alpha, .Nu],
    [.Alpha, .Rho, .Omega, .Mu, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Upsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Nu],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omicron, .Nu],
    [.Eta, .Sigma, .Upsilon, .Chi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta, .Nu]
  ]
theorem v2_295_pair : verseCount .Greek v2_295 = 75 ∧ verseTotal .Greek v2_295 = 8346 := ⟨rfl, rfl⟩

/-- Luke 24:1 (Pym 70, 8621). -/
def v2_296 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Delta, .Epsilon],
    [.Mu, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omega, .Nu],
    [.Omicron, .Rho, .Theta, .Rho, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Mu, .Nu, .Eta, .Mu, .Alpha],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Phi, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Alpha],
    [.Eta, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Alpha, .Nu],
    [.Alpha, .Rho, .Omega, .Mu, .Alpha, .Tau, .Alpha]
  ]
theorem v2_296_pair : verseCount .Greek v2_296 = 70 ∧ verseTotal .Greek v2_296 = 8621 := ⟨rfl, rfl⟩

/-- Luke 24:2 (Pym 44, 3818). -/
def v2_297 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Iota, .Theta, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Epsilon, .Kappa, .Upsilon, .Lambda, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Upsilon]
  ]
theorem v2_297_pair : verseCount .Greek v2_297 = 44 ∧ verseTotal .Greek v2_297 = 3818 := ⟨rfl, rfl⟩

/-- Luke 24:3 (Pym 27, 4055). -/
def v2_298 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Chi],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha]
  ]
theorem v2_298_pair : verseCount .Greek v2_298 = 27 ∧ verseTotal .Greek v2_298 = 4055 := ⟨rfl, rfl⟩

/-- Luke 24:4 (Pym 89, 10104). -/
def v2_299 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Pi, .Omicron, .Rho, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Delta, .Upsilon, .Omicron],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Epsilon, .Sigma, .Theta, .Eta, .Tau, .Iota],
    [.Alpha, .Sigma, .Tau, .Rho, .Alpha, .Pi, .Tau, .Omicron, .Upsilon, .Sigma, .Eta]
  ]
theorem v2_299_pair : verseCount .Greek v2_299 = 89 ∧ verseTotal .Greek v2_299 = 10104 := ⟨rfl, rfl⟩

/-- Luke 24:5 (Pym 97, 14569). -/
def v2_300 : VerseOf .Greek := [
    [.Epsilon, .Mu, .Phi, .Omicron, .Beta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Lambda, .Iota, .Nu, .Omicron, .Upsilon, .Sigma, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Iota],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Zeta, .Omega, .Nu, .Tau, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu]
  ]
theorem v2_300_pair : verseCount .Greek v2_300 = 97 ∧ verseTotal .Greek v2_300 = 14569 := ⟨rfl, rfl⟩

/-- Luke 24:6 (Pym 60, 6122). -/
def v2_301 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omega, .Delta, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Eta, .Gamma, .Epsilon, .Rho, .Theta, .Eta],
    [.Mu, .Nu, .Eta, .Sigma, .Theta, .Eta, .Tau, .Epsilon],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Tau, .Iota],
    [.Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha]
  ]
theorem v2_301_pair : verseCount .Greek v2_301 = 60 ∧ verseTotal .Greek v2_301 = 6122 := ⟨rfl, rfl⟩

/-- Luke 24:7 (Pym 104, 13736). -/
def v2_302 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Delta, .Epsilon, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Tau, .Rho, .Iota, .Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v2_302_pair : verseCount .Greek v2_302 = 104 ∧ verseTotal .Greek v2_302 = 13736 := ⟨rfl, rfl⟩

/-- Luke 24:8 (Pym 28, 4222). -/
def v2_303 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Nu, .Eta, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Omega, .Nu],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_303_pair : verseCount .Greek v2_303 = 28 ∧ verseTotal .Greek v2_303 = 4222 := ⟨rfl, rfl⟩

/-- Luke 24:9 (Pym 78, 7354). -/
def v2_304 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Sigma, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v2_304_pair : verseCount .Greek v2_304 = 78 ∧ verseTotal .Greek v2_304 = 7354 := ⟨rfl, rfl⟩

/-- Luke 24:10 (Pym 95, 8821). -/
def v2_305 : VerseOf .Greek := [
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Eta],
    [.Mu, .Alpha, .Gamma, .Delta, .Alpha, .Lambda, .Eta, .Nu, .Eta],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha],
    [.Eta],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Lambda, .Omicron, .Iota, .Pi, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha]
  ]
theorem v2_305_pair : verseCount .Greek v2_305 = 95 ∧ verseTotal .Greek v2_305 = 8821 := ⟨rfl, rfl⟩

/-- Luke 24:11 (Pym 62, 8699). -/
def v2_306 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Phi, .Alpha, .Nu, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omega, .Sigma, .Epsilon, .Iota],
    [.Lambda, .Eta, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Alpha],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v2_306_pair : verseCount .Greek v2_306 = 62 ∧ verseTotal .Greek v2_306 = 8699 := ⟨rfl, rfl⟩

/-- Luke 24:12 (Pym 102, 8432). -/
def v2_307 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Delta, .Rho, .Alpha, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Upsilon, .Psi, .Alpha, .SigmaFinal],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Iota],
    [.Tau, .Alpha],
    [.Omicron, .Theta, .Omicron, .Nu, .Iota, .Alpha],
    [.Mu, .Omicron, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Zeta, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v2_307_pair : verseCount .Greek v2_307 = 102 ∧ verseTotal .Greek v2_307 = 8432 := ⟨rfl, rfl⟩

/-- Luke 24:13 (Pym 104, 11239). -/
def v2_308 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Delta, .Upsilon, .Omicron],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Omega, .Mu, .Eta, .Nu],
    [.Alpha, .Pi, .Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Sigma, .Tau, .Alpha, .Delta, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Alpha, .Pi, .Omicron],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Eta],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Epsilon, .Mu, .Mu, .Alpha, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v2_308_pair : verseCount .Greek v2_308 = 104 ∧ verseTotal .Greek v2_308 = 11239 := ⟨rfl, rfl⟩

/-- Luke 24:14 (Pym 58, 9874). -/
def v2_309 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Omega, .Mu, .Iota, .Lambda, .Omicron, .Upsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Upsilon, .Mu, .Beta, .Epsilon, .Beta, .Eta, .Kappa, .Omicron, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v2_309_pair : verseCount .Greek v2_309 = 58 ∧ verseTotal .Greek v2_309 = 9874 := ⟨rfl, rfl⟩

/-- Luke 24:15 (Pym 77, 9199). -/
def v2_310 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Mu, .Iota, .Lambda, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Zeta, .Eta, .Tau, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Gamma, .Gamma, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v2_310_pair : verseCount .Greek v2_310 = 77 ∧ verseTotal .Greek v2_310 = 9199 := ⟨rfl, rfl⟩

/-- Luke 24:16 (Pym 46, 6334). -/
def v2_311 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omega, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v2_311_pair : verseCount .Greek v2_311 = 46 ∧ verseTotal .Greek v2_311 = 6334 := ⟨rfl, rfl⟩

/-- Luke 24:17 (Pym 94, 10376). -/
def v2_312 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Iota, .Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Sigma, .Kappa, .Upsilon, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota]
  ]
theorem v2_312_pair : verseCount .Greek v2_312 = 94 ∧ verseTotal .Greek v2_312 = 10376 := ⟨rfl, rfl⟩

/-- Luke 24:18 (Pym 116, 10497). -/
def v2_313 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Lambda, .Epsilon, .Omicron, .Pi, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Sigma, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Omicron, .Iota, .Kappa, .Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Nu, .Omega, .SigmaFinal],
    [.Tau, .Alpha],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v2_313_pair : verseCount .Greek v2_313 = 116 ∧ verseTotal .Greek v2_313 = 10497 := ⟨rfl, rfl⟩

/-- Luke 24:19 (Pym 126, 14548). -/
def v2_314 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Alpha],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Alpha, .Zeta, .Alpha, .Rho, .Eta, .Nu, .Omicron, .Upsilon],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Epsilon, .Nu, .Alpha, .Nu, .Tau, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon]
  ]
theorem v2_314_pair : verseCount .Greek v2_314 = 126 ∧ verseTotal .Greek v2_314 = 14548 := ⟨rfl, rfl⟩

/-- Luke 24:20 (Pym 81, 10909). -/
def v2_315 : VerseOf .Greek := [
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Mu, .Alpha],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v2_315_pair : verseCount .Greek v2_315 = 81 ∧ verseTotal .Greek v2_315 = 10909 := ⟨rfl, rfl⟩

/-- Luke 24:21 (Pym 117, 12705). -/
def v2_316 : VerseOf .Greek := [
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Eta, .Lambda, .Pi, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omega, .Nu],
    [.Lambda, .Upsilon, .Tau, .Rho, .Omicron, .Upsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Gamma, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Rho, .Iota, .Tau, .Eta, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Alpha, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Phi],
    [.Omicron, .Upsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron]
  ]
theorem v2_316_pair : verseCount .Greek v2_316 = 117 ∧ verseTotal .Greek v2_316 = 12705 := ⟨rfl, rfl⟩

/-- Luke 24:22 (Pym 69, 4710). -/
def v2_317 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Epsilon, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Alpha, .Iota],
    [.Omicron, .Rho, .Theta, .Rho, .Iota, .Nu, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu]
  ]
theorem v2_317_pair : verseCount .Greek v2_317 = 69 ∧ verseTotal .Greek v2_317 = 4710 := ⟨rfl, rfl⟩

/-- Luke 24:23 (Pym 82, 9094). -/
def v2_318 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Pi, .Tau, .Alpha, .Sigma, .Iota, .Alpha, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega, .Nu],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Epsilon, .Nu, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Zeta, .Eta, .Nu]
  ]
theorem v2_318_pair : verseCount .Greek v2_318 = 82 ∧ verseTotal .Greek v2_318 = 9094 := ⟨rfl, rfl⟩

/-- Luke 24:24 (Pym 89, 9351). -/
def v2_319 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu]
  ]
theorem v2_319_pair : verseCount .Greek v2_319 = 89 ∧ verseTotal .Greek v2_319 = 9351 := ⟨rfl, rfl⟩

/-- Luke 24:25 (Pym 90, 9099). -/
def v2_320 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omega],
    [.Alpha, .Nu, .Omicron, .Eta, .Tau, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Rho, .Alpha, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v2_320_pair : verseCount .Greek v2_320 = 90 ∧ verseTotal .Greek v2_320 = 9099 := ⟨rfl, rfl⟩

/-- Luke 24:26 (Pym 57, 6295). -/
def v2_321 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Delta, .Epsilon, .Iota],
    [.Pi, .Alpha, .Theta, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_321_pair : verseCount .Greek v2_321 = 57 ∧ verseTotal .Greek v2_321 = 6295 := ⟨rfl, rfl⟩

/-- Luke 24:27 (Pym 94, 13078). -/
def v2_322 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu],
    [.Delta, .Iota, .Epsilon, .Rho, .Mu, .Eta, .Nu, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Phi, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_322_pair : verseCount .Greek v2_322 = 94 ∧ verseTotal .Greek v2_322 = 13078 := ⟨rfl, rfl⟩

/-- Luke 24:28 (Pym 74, 8168). -/
def v2_323 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Gamma, .Gamma, .Iota, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Omega, .Mu, .Eta, .Nu],
    [.Omicron, .Upsilon],
    [.Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Tau, .Omicron],
    [.Pi, .Omicron, .Rho, .Rho, .Omega, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v2_323_pair : verseCount .Greek v2_323 = 74 ∧ verseTotal .Greek v2_323 = 8168 := ⟨rfl, rfl⟩

/-- Luke 24:29 (Pym 109, 8586). -/
def v2_324 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Beta, .Iota, .Alpha, .Sigma, .Alpha, .Nu, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Iota, .Nu, .Omicron, .Nu],
    [.Mu, .Epsilon, .Theta],
    [.Eta, .Mu, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Pi, .Epsilon, .Rho, .Alpha, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Epsilon, .Kappa, .Lambda, .Iota, .Kappa, .Epsilon, .Nu],
    [.Eta, .Delta, .Eta],
    [.Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v2_324_pair : verseCount .Greek v2_324 = 109 ∧ verseTotal .Greek v2_324 = 8586 := ⟨rfl, rfl⟩

/-- Luke 24:30 (Pym 84, 9438). -/
def v2_325 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Lambda, .Iota, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Lambda, .Alpha, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Delta, .Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v2_325_pair : verseCount .Greek v2_325 = 84 ∧ verseTotal .Greek v2_325 = 9438 := ⟨rfl, rfl⟩

/-- Luke 24:31 (Pym 75, 9630). -/
def v2_326 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Eta, .Nu, .Omicron, .Iota, .Chi, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Gamma, .Nu, .Omega, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Phi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v2_326_pair : verseCount .Greek v2_326 = 75 ∧ verseTotal .Greek v2_326 = 9630 := ⟨rfl, rfl⟩

/-- Luke 24:32 (Pym 94, 8993). -/
def v2_327 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota, .Omicron, .Mu, .Epsilon, .Nu, .Eta],
    [.Eta, .Nu],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Eta, .Mu, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Delta, .Omega],
    [.Omega, .SigmaFinal],
    [.Delta, .Iota, .Eta, .Nu, .Omicron, .Iota, .Gamma, .Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Phi, .Alpha, .SigmaFinal]
  ]
theorem v2_327_pair : verseCount .Greek v2_327 = 94 ∧ verseTotal .Greek v2_327 = 8993 := ⟨rfl, rfl⟩

/-- Luke 24:33 (Pym 91, 11482). -/
def v2_328 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Eta],
    [.Omega, .Rho, .Alpha],
    [.Upsilon, .Pi, .Epsilon, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu],
    [.Eta, .Theta, .Rho, .Omicron, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v2_328_pair : verseCount .Greek v2_328 = 91 ∧ verseTotal .Greek v2_328 = 11482 := ⟨rfl, rfl⟩

/-- Luke 24:34 (Pym 42, 5920). -/
def v2_329 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Nu, .Tau, .Omega, .SigmaFinal],
    [.Eta, .Gamma, .Epsilon, .Rho, .Theta, .Eta],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Phi, .Theta, .Eta],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Iota]
  ]
theorem v2_329_pair : verseCount .Greek v2_329 = 42 ∧ verseTotal .Greek v2_329 = 5920 := ⟨rfl, rfl⟩

/-- Luke 24:35 (Pym 62, 8673). -/
def v2_330 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Xi, .Eta, .Gamma, .Omicron, .Upsilon, .Nu, .Tau, .Omicron],
    [.Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Delta, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Gamma, .Nu, .Omega, .Sigma, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Lambda, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_330_pair : verseCount .Greek v2_330 = 62 ∧ verseTotal .Greek v2_330 = 8673 := ⟨rfl, rfl⟩

/-- Luke 24:36 (Pym 41, 8428). -/
def v2_331 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Eta],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v2_331_pair : verseCount .Greek v2_331 = 41 ∧ verseTotal .Greek v2_331 = 8428 := ⟨rfl, rfl⟩

/-- Luke 24:37 (Pym 51, 4241). -/
def v2_332 : VerseOf .Greek := [
    [.Pi, .Tau, .Omicron, .Eta, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Phi, .Omicron, .Beta, .Omicron, .Iota],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Delta, .Omicron, .Kappa, .Omicron, .Upsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Theta, .Epsilon, .Omega, .Rho, .Epsilon, .Iota, .Nu]
  ]
theorem v2_332_pair : verseCount .Greek v2_332 = 51 ∧ verseTotal .Greek v2_332 = 4241 := ⟨rfl, rfl⟩

/-- Luke 24:38 (Pym 77, 6305). -/
def v2_333 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Iota],
    [.Tau, .Epsilon, .Tau, .Alpha, .Rho, .Alpha, .Gamma, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Iota],
    [.Delta, .Iota, .Alpha, .Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Mu, .Omicron, .Iota],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v2_333_pair : verseCount .Greek v2_333 = 77 ∧ verseTotal .Greek v2_333 = 6305 := ⟨rfl, rfl⟩

/-- Luke 24:39 (Pym 118, 14829). -/
def v2_334 : VerseOf .Greek := [
    [.Iota, .Delta, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Psi, .Eta, .Lambda, .Alpha, .Phi, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Sigma, .Tau, .Epsilon, .Alpha],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Theta, .Epsilon, .Omega, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha]
  ]
theorem v2_334_pair : verseCount .Greek v2_334 = 118 ∧ verseTotal .Greek v2_334 = 14829 := ⟨rfl, rfl⟩

/-- Luke 24:40 (Pym 47, 6009). -/
def v2_335 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Iota, .Pi, .Omega, .Nu],
    [.Epsilon, .Delta, .Epsilon, .Iota, .Xi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal]
  ]
theorem v2_335_pair : verseCount .Greek v2_335 = 47 ∧ verseTotal .Greek v2_335 = 6009 := ⟨rfl, rfl⟩

/-- Luke 24:41 (Pym 78, 11158). -/
def v2_336 : VerseOf .Greek := [
    [.Epsilon, .Tau, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Iota],
    [.Beta, .Rho, .Omega, .Sigma, .Iota, .Mu, .Omicron, .Nu],
    [.Epsilon, .Nu, .Theta, .Alpha, .Delta, .Epsilon]
  ]
theorem v2_336_pair : verseCount .Greek v2_336 = 78 ∧ verseTotal .Greek v2_336 = 11158 := ⟨rfl, rfl⟩

/-- Luke 24:42 (Pym 32, 5179). -/
def v2_337 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Epsilon, .Delta, .Omega, .Kappa, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Iota, .Chi, .Theta, .Upsilon, .Omicron, .SigmaFinal],
    [.Omicron, .Pi, .Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v2_337_pair : verseCount .Greek v2_337 = 32 ∧ verseTotal .Greek v2_337 = 5179 := ⟨rfl, rfl⟩

/-- Luke 24:43 (Pym 26, 4094). -/
def v2_338 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Phi, .Alpha, .Gamma, .Epsilon, .Nu]
  ]
theorem v2_338_pair : verseCount .Greek v2_338 = 26 ∧ verseTotal .Greek v2_338 = 4094 := ⟨rfl, rfl⟩

/-- Luke 24:44 (Pym 140, 18082). -/
def v2_339 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Tau, .Iota],
    [.Omega, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Delta, .Epsilon, .Iota],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Nu, .Omicron, .Mu, .Omega],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Psi, .Alpha, .Lambda, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Epsilon, .Mu, .Omicron, .Upsilon]
  ]
theorem v2_339_pair : verseCount .Greek v2_339 = 140 ∧ verseTotal .Greek v2_339 = 18082 := ⟨rfl, rfl⟩

/-- Luke 24:45 (Pym 45, 6285). -/
def v2_340 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Delta, .Iota, .Eta, .Nu, .Omicron, .Iota, .Xi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Nu, .Iota, .Epsilon, .Nu, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Phi, .Alpha, .SigmaFinal]
  ]
theorem v2_340_pair : verseCount .Greek v2_340 = 45 ∧ verseTotal .Greek v2_340 = 6285 := ⟨rfl, rfl⟩

/-- Luke 24:46 (Pym 79, 8602). -/
def v2_341 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Theta, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Tau, .Eta],
    [.Tau, .Rho, .Iota, .Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha]
  ]
theorem v2_341_pair : verseCount .Greek v2_341 = 79 ∧ verseTotal .Greek v2_341 = 8602 := ⟨rfl, rfl⟩

/-- Luke 24:47 (Pym 92, 9142). -/
def v2_342 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Eta, .Rho, .Upsilon, .Chi, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Epsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Alpha, .Rho, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu]
  ]
theorem v2_342_pair : verseCount .Greek v2_342 = 92 ∧ verseTotal .Greek v2_342 = 9142 := ⟨rfl, rfl⟩

/-- Luke 24:48 (Pym 23, 4231). -/
def v2_343 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v2_343_pair : verseCount .Greek v2_343 = 23 ∧ verseTotal .Greek v2_343 = 4231 := ⟨rfl, rfl⟩

/-- Luke 24:49 (Pym 104, 13141). -/
def v2_344 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Xi, .Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Lambda, .Lambda, .Omega],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Phi],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Epsilon, .Nu, .Delta, .Upsilon, .Sigma, .Eta, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Xi],
    [.Upsilon, .Psi, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu]
  ]
theorem v2_344_pair : verseCount .Greek v2_344 = 104 ∧ verseTotal .Greek v2_344 = 13141 := ⟨rfl, rfl⟩

/-- Luke 24:50 (Pym 69, 8249). -/
def v2_345 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Eta, .Gamma, .Alpha, .Gamma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Beta, .Eta, .Theta, .Alpha, .Nu, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v2_345_pair : verseCount .Greek v2_345 = 69 ∧ verseTotal .Greek v2_345 = 8249 := ⟨rfl, rfl⟩

/-- Luke 24:51 (Pym 71, 8991). -/
def v2_346 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Sigma, .Tau, .Eta],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Phi, .Epsilon, .Rho, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu]
  ]
theorem v2_346_pair : verseCount .Greek v2_346 = 71 ∧ verseTotal .Greek v2_346 = 8991 := ⟨rfl, rfl⟩

/-- Luke 24:52 (Pym 66, 7772). -/
def v2_347 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Chi, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .SigmaFinal]
  ]
theorem v2_347_pair : verseCount .Greek v2_347 = 66 ∧ verseTotal .Greek v2_347 = 7772 := ⟨rfl, rfl⟩

/-- Luke 24:53 (Pym 42, 5163). -/
def v2_348 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu]
  ]
theorem v2_348_pair : verseCount .Greek v2_348 = 42 ∧ verseTotal .Greek v2_348 = 5163 := ⟨rfl, rfl⟩
