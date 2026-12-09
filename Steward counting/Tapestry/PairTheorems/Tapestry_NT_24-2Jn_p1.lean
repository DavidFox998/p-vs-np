/-!
# The Tapestry — NT 24-2Jn, part 1 of 1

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


/-- 2 John 1:1 (Pym 112, 11601). -/
def v0_0 : VerseOf .Greek := [
    [.Omicron],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Kappa, .Tau, .Eta],
    [.Kappa, .Upsilon, .Rho, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega],
    [.Epsilon, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Omega],
    [.Mu, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Epsilon, .Gamma, .Nu, .Omega, .Kappa, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v0_0_pair : verseCount .Greek v0_0 = 112 ∧ verseTotal .Greek v0_0 = 11601 := ⟨rfl, rfl⟩

/-- 2 John 1:2 (Pym 57, 4820). -/
def v0_1 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Theta],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha]
  ]
theorem v0_1_pair : verseCount .Greek v0_1 = 57 ∧ verseTotal .Greek v0_1 = 4820 := ⟨rfl, rfl⟩

/-- 2 John 1:3 (Pym 94, 10282). -/
def v0_2 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Mu, .Epsilon, .Theta],
    [.Eta, .Mu, .Omega, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta]
  ]
theorem v0_2_pair : verseCount .Greek v0_2 = 94 ∧ verseTotal .Greek v0_2 = 10282 := ⟨rfl, rfl⟩

/-- 2 John 1:4 (Pym 88, 10004). -/
def v0_3 : VerseOf .Greek := [
    [.Epsilon, .Chi, .Alpha, .Rho, .Eta, .Nu],
    [.Lambda, .Iota, .Alpha, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Eta, .Kappa, .Alpha],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omega, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v0_3_pair : verseCount .Greek v0_3 = 88 ∧ verseTotal .Greek v0_3 = 10004 := ⟨rfl, rfl⟩

/-- 2 John 1:5 (Pym 84, 11428). -/
def v0_4 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Epsilon, .Rho, .Omega, .Tau, .Omega],
    [.Sigma, .Epsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Alpha],
    [.Omicron, .Upsilon, .Chi],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota, .Nu, .Eta, .Nu],
    [.Gamma, .Rho, .Alpha, .Phi, .Omega, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Eta, .Nu],
    [.Epsilon, .Iota, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Mu, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_4_pair : verseCount .Greek v0_4 = 84 ∧ verseTotal .Greek v0_4 = 11428 := ⟨rfl, rfl⟩

/-- 2 John 1:6 (Pym 106, 12071). -/
def v0_5 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omega, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Eta],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Pi],
    [.Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Eta, .Tau, .Epsilon]
  ]
theorem v0_5_pair : verseCount .Greek v0_5 = 106 ∧ verseTotal .Greek v0_5 = 12071 := ⟨rfl, rfl⟩

/-- 2 John 1:7 (Pym 111, 11156). -/
def v0_6 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Pi, .Lambda, .Alpha, .Nu, .Omicron, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Eta],
    [.Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Pi, .Lambda, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Nu, .Tau, .Iota, .Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_6_pair : verseCount .Greek v0_6 = 111 ∧ verseTotal .Greek v0_6 = 11156 := ⟨rfl, rfl⟩

/-- 2 John 1:8 (Pym 64, 4151). -/
def v0_7 : VerseOf .Greek := [
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Eta, .Tau, .Epsilon],
    [.Alpha],
    [.Epsilon, .Iota, .Rho, .Gamma, .Alpha, .Sigma, .Alpha, .Mu, .Epsilon, .Theta, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Mu, .Iota, .Sigma, .Theta, .Omicron, .Nu],
    [.Pi, .Lambda, .Eta, .Rho, .Eta],
    [.Alpha, .Pi, .Omicron, .Lambda, .Alpha, .Beta, .Eta, .Tau, .Epsilon]
  ]
theorem v0_7_pair : verseCount .Greek v0_7 = 64 ∧ verseTotal .Greek v0_7 = 4151 := ⟨rfl, rfl⟩

/-- 2 John 1:9 (Pym 99, 12747). -/
def v0_8 : VerseOf .Greek := [
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Pi, .Rho, .Omicron, .Alpha, .Gamma, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Delta, .Iota, .Delta, .Alpha, .Chi, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Omicron],
    [.Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Delta, .Iota, .Delta, .Alpha, .Chi, .Eta],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota]
  ]
theorem v0_8_pair : verseCount .Greek v0_8 = 99 ∧ verseTotal .Greek v0_8 = 12747 := ⟨rfl, rfl⟩

/-- 2 John 1:10 (Pym 93, 10235). -/
def v0_9 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Chi, .Eta, .Nu],
    [.Omicron, .Upsilon],
    [.Phi, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Mu, .Eta],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Alpha, .Iota, .Rho, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Mu, .Eta],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Epsilon]
  ]
theorem v0_9_pair : verseCount .Greek v0_9 = 93 ∧ verseTotal .Greek v0_9 = 10235 := ⟨rfl, rfl⟩

/-- 2 John 1:11 (Pym 55, 7661). -/
def v0_10 : VerseOf .Greek := [
    [.Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Chi, .Alpha, .Iota, .Rho, .Epsilon, .Iota, .Nu],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Epsilon, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_10_pair : verseCount .Greek v0_10 = 55 ∧ verseTotal .Greek v0_10 = 7661 := ⟨rfl, rfl⟩

/-- 2 John 1:12 (Pym 125, 13446). -/
def v0_11 : VerseOf .Greek := [
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Gamma, .Rho, .Alpha, .Phi, .Epsilon, .Iota, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Beta, .Omicron, .Upsilon, .Lambda, .Eta, .Theta, .Eta, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Chi, .Alpha, .Rho, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Lambda, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Lambda, .Pi, .Iota, .Zeta, .Omega],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Eta],
    [.Chi, .Alpha, .Rho, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Mu, .Epsilon, .Nu, .Eta],
    [.Eta]
  ]
theorem v0_11_pair : verseCount .Greek v0_11 = 125 ∧ verseTotal .Greek v0_11 = 13446 := ⟨rfl, rfl⟩

/-- 2 John 1:13 (Pym 42, 4509). -/
def v0_12 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Sigma, .Epsilon],
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Eta, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Kappa, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_12_pair : verseCount .Greek v0_12 = 42 ∧ verseTotal .Greek v0_12 = 4509 := ⟨rfl, rfl⟩
