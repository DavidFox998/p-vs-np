/-!
# The Tapestry — NT 04-Jn, part 1 of 3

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


/-- John 1:1 (Pym 51, 3617). -/
def v0_0 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Alpha, .Rho, .Chi, .Eta],
    [.Eta, .Nu],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal]
  ]
theorem v0_0_pair : verseCount .Greek v0_0 = 51 ∧ verseTotal .Greek v0_0 = 3617 := ⟨rfl, rfl⟩

/-- John 1:2 (Pym 24, 2866). -/
def v0_1 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Rho, .Chi, .Eta],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu]
  ]
theorem v0_1_pair : verseCount .Greek v0_1 = 24 ∧ verseTotal .Greek v0_1 = 2866 := ⟨rfl, rfl⟩

/-- John 1:3 (Pym 53, 6195). -/
def v0_2 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Omicron],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu]
  ]
theorem v0_2_pair : verseCount .Greek v0_2 = 53 ∧ verseTotal .Greek v0_2 = 6195 := ⟨rfl, rfl⟩

/-- John 1:4 (Pym 36, 8251). -/
def v0_3 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Zeta, .Omega, .Eta],
    [.Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Zeta, .Omega, .Eta],
    [.Eta, .Nu],
    [.Tau, .Omicron],
    [.Phi, .Omega, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu]
  ]
theorem v0_3_pair : verseCount .Greek v0_3 = 36 ∧ verseTotal .Greek v0_3 = 8251 := ⟨rfl, rfl⟩

/-- John 1:5 (Pym 49, 5736). -/
def v0_4 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Phi, .Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Kappa, .Omicron, .Tau, .Iota, .Alpha],
    [.Phi, .Alpha, .Iota, .Nu, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Sigma, .Kappa, .Omicron, .Tau, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Nu]
  ]
theorem v0_4_pair : verseCount .Greek v0_4 = 49 ∧ verseTotal .Greek v0_4 = 5736 := ⟨rfl, rfl⟩

/-- John 1:6 (Pym 51, 6247). -/
def v0_5 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Alpha, .Lambda, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal]
  ]
theorem v0_5_pair : verseCount .Greek v0_5 = 51 ∧ verseTotal .Greek v0_5 = 6247 := ⟨rfl, rfl⟩

/-- John 1:7 (Pym 73, 10549). -/
def v0_6 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Sigma, .Eta],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Phi, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_6_pair : verseCount .Greek v0_6 = 73 ∧ verseTotal .Greek v0_6 = 10549 := ⟨rfl, rfl⟩

/-- John 1:8 (Pym 44, 6892). -/
def v0_7 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Phi, .Omega, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Sigma, .Eta],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Phi, .Omega, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_7_pair : verseCount .Greek v0_7 = 44 ∧ verseTotal .Greek v0_7 = 6892 := ⟨rfl, rfl⟩

/-- John 1:9 (Pym 59, 7895). -/
def v0_8 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Tau, .Omicron],
    [.Phi, .Omega, .SigmaFinal],
    [.Tau, .Omicron],
    [.Alpha, .Lambda, .Eta, .Theta, .Iota, .Nu, .Omicron, .Nu],
    [.Omicron],
    [.Phi, .Omega, .Tau, .Iota, .Zeta, .Epsilon, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu]
  ]
theorem v0_8_pair : verseCount .Greek v0_8 = 59 ∧ verseTotal .Greek v0_8 = 7895 := ⟨rfl, rfl⟩

/-- John 1:10 (Pym 57, 7537). -/
def v0_9 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega],
    [.Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Nu, .Omega]
  ]
theorem v0_9_pair : verseCount .Greek v0_9 = 57 ∧ verseTotal .Greek v0_9 = 7537 := ⟨rfl, rfl⟩

/-- John 1:11 (Pym 40, 2488). -/
def v0_10 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Iota, .Delta, .Iota, .Alpha],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Iota, .Delta, .Iota, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu]
  ]
theorem v0_10_pair : verseCount .Greek v0_10 = 40 ∧ verseTotal .Greek v0_10 = 2488 := ⟨rfl, rfl⟩

/-- John 1:12 (Pym 84, 9434). -/
def v0_11 : VerseOf .Greek := [
    [.Omicron, .Sigma, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_11_pair : verseCount .Greek v0_11 = 84 ∧ verseTotal .Greek v0_11 = 9434 := ⟨rfl, rfl⟩

/-- John 1:13 (Pym 76, 6146). -/
def v0_12 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Xi],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Kappa],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Kappa],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Kappa],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_12_pair : verseCount .Greek v0_12 = 76 ∧ verseTotal .Greek v0_12 = 6146 := ⟨rfl, rfl⟩

/-- John 1:14 (Pym 115, 9904). -/
def v0_13 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Xi],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Kappa, .Eta, .Nu, .Omega, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Epsilon, .Alpha, .Sigma, .Alpha, .Mu, .Epsilon, .Theta, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Omega, .SigmaFinal],
    [.Mu, .Omicron, .Nu, .Omicron, .Gamma, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Lambda, .Eta, .Rho, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_13_pair : verseCount .Greek v0_13 = 115 ∧ verseTotal .Greek v0_13 = 9904 := ⟨rfl, rfl⟩

/-- John 1:15 (Pym 105, 12630). -/
def v0_14 : VerseOf .Greek := [
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Epsilon, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Epsilon, .Kappa, .Rho, .Alpha, .Gamma, .Epsilon, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Omicron],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Eta, .Nu]
  ]
theorem v0_14_pair : verseCount .Greek v0_14 = 105 ∧ verseTotal .Greek v0_14 = 12630 := ⟨rfl, rfl⟩

/-- John 1:16 (Pym 61, 7511). -/
def v0_15 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Alpha, .Nu, .Tau, .Iota],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_15_pair : verseCount .Greek v0_15 = 61 ∧ verseTotal .Greek v0_15 = 7511 := ⟨rfl, rfl⟩

/-- John 1:17 (Pym 63, 7279). -/
def v0_16 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Eta],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron]
  ]
theorem v0_16_pair : verseCount .Greek v0_16 = 63 ∧ verseTotal .Greek v0_16 = 7279 := ⟨rfl, rfl⟩

/-- John 1:18 (Pym 76, 8330). -/
def v0_17 : VerseOf .Greek := [
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Epsilon, .Nu],
    [.Pi, .Omega, .Pi, .Omicron, .Tau, .Epsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Gamma, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Lambda, .Pi, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Gamma, .Eta, .Sigma, .Alpha, .Tau, .Omicron]
  ]
theorem v0_17_pair : verseCount .Greek v0_17 = 76 ∧ verseTotal .Greek v0_17 = 8330 := ⟨rfl, rfl⟩

/-- John 1:19 (Pym 108, 13755). -/
def v0_18 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Epsilon, .Xi],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Omega, .Nu],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Upsilon, .Iota, .Tau, .Alpha, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Rho, .Omega, .Tau, .Eta, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Sigma, .Upsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Iota]
  ]
theorem v0_18_pair : verseCount .Greek v0_18 = 108 ∧ verseTotal .Greek v0_18 = 13755 := ⟨rfl, rfl⟩

/-- John 1:20 (Pym 61, 7165). -/
def v0_19 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Rho, .Nu, .Eta, .Sigma, .Alpha, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_19_pair : verseCount .Greek v0_19 = 61 ∧ verseTotal .Greek v0_19 = 7165 := ⟨rfl, rfl⟩

/-- John 1:21 (Pym 71, 7337). -/
def v0_20 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Sigma, .Upsilon],
    [.Eta, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Omicron],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Sigma, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Omicron, .Upsilon]
  ]
theorem v0_20_pair : verseCount .Greek v0_20 = 71 ∧ verseTotal .Greek v0_20 = 7337 := ⟨rfl, rfl⟩

/-- John 1:22 (Pym 69, 8242). -/
def v0_21 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Sigma, .Iota, .Nu],
    [.Delta, .Omega, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .Sigma, .Iota, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_21_pair : verseCount .Greek v0_21 = 69 ∧ verseTotal .Greek v0_21 = 8242 := ⟨rfl, rfl⟩

/-- John 1:23 (Pym 72, 11145). -/
def v0_22 : VerseOf .Greek := [
    [.Epsilon, .Phi, .Eta],
    [.Epsilon, .Gamma, .Omega],
    [.Phi, .Omega, .Nu, .Eta],
    [.Beta, .Omicron, .Omega, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Rho, .Eta, .Mu, .Omega],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .Nu, .Alpha, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Eta, .Sigma, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_22_pair : verseCount .Greek v0_22 = 72 ∧ verseTotal .Greek v0_22 = 11145 := ⟨rfl, rfl⟩

/-- John 1:24 (Pym 33, 3929). -/
def v0_23 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Alpha, .Lambda, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omega, .Nu]
  ]
theorem v0_23_pair : verseCount .Greek v0_23 = 33 ∧ verseTotal .Greek v0_23 = 3929 := ⟨rfl, rfl⟩

/-- John 1:25 (Pym 81, 10655). -/
def v0_24 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Zeta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Sigma, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Eta, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Omicron],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_24_pair : verseCount .Greek v0_24 = 81 ∧ verseTotal .Greek v0_24 = 10655 := ⟨rfl, rfl⟩

/-- John 1:26 (Pym 76, 10117). -/
def v0_25 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Zeta, .Omega],
    [.Epsilon, .Nu],
    [.Upsilon, .Delta, .Alpha, .Tau, .Iota],
    [.Mu, .Epsilon, .Sigma, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Nu],
    [.Omicron, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon]
  ]
theorem v0_25_pair : verseCount .Greek v0_25 = 76 ∧ verseTotal .Greek v0_25 = 10117 := ⟨rfl, rfl⟩

/-- John 1:27 (Pym 66, 9673). -/
def v0_26 : VerseOf .Greek := [
    [.Omicron],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Alpha, .Xi, .Iota, .Omicron, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Lambda, .Upsilon, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Mu, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Omicron, .Delta, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_26_pair : verseCount .Greek v0_26 = 66 ∧ verseTotal .Greek v0_26 = 9673 := ⟨rfl, rfl⟩

/-- John 1:28 (Pym 59, 6404). -/
def v0_27 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Beta, .Eta, .Theta, .Alpha, .Nu, .Iota, .Alpha],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Pi, .Epsilon, .Rho, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Omicron, .Rho, .Delta, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Omicron],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Zeta, .Omega, .Nu]
  ]
theorem v0_27_pair : verseCount .Greek v0_27 = 59 ∧ verseTotal .Greek v0_27 = 6404 := ⟨rfl, rfl⟩

/-- John 1:29 (Pym 93, 9825). -/
def v0_28 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Epsilon, .Pi, .Alpha, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Iota, .Delta, .Epsilon],
    [.Omicron],
    [.Alpha, .Mu, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron],
    [.Alpha, .Iota, .Rho, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_28_pair : verseCount .Greek v0_28 = 93 ∧ verseTotal .Greek v0_28 = 9825 := ⟨rfl, rfl⟩

/-- John 1:30 (Pym 78, 10556). -/
def v0_29 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Eta, .Nu]
  ]
theorem v0_29_pair : verseCount .Greek v0_29 = 78 ∧ verseTotal .Greek v0_29 = 10556 := ⟨rfl, rfl⟩

/-- John 1:31 (Pym 70, 9406). -/
def v0_30 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Delta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Iota, .Nu, .Alpha],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Theta, .Eta],
    [.Tau, .Omega],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Nu],
    [.Upsilon, .Delta, .Alpha, .Tau, .Iota],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Zeta, .Omega, .Nu]
  ]
theorem v0_30_pair : verseCount .Greek v0_30 = 70 ∧ verseTotal .Greek v0_30 = 9406 := ⟨rfl, rfl⟩

/-- John 1:32 (Pym 93, 9558). -/
def v0_31 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Sigma, .Epsilon, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Epsilon, .Theta, .Epsilon, .Alpha, .Mu, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Nu],
    [.Omega, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Tau, .Epsilon, .Rho, .Alpha, .Nu],
    [.Epsilon, .Xi],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Epsilon, .Iota, .Nu, .Epsilon, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_31_pair : verseCount .Greek v0_31 = 93 ∧ verseTotal .Greek v0_31 = 9558 := ⟨rfl, rfl⟩

/-- John 1:33 (Pym 136, 13460). -/
def v0_32 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Delta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Zeta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Upsilon, .Delta, .Alpha, .Tau, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Phi],
    [.Omicron, .Nu],
    [.Alpha, .Nu],
    [.Iota, .Delta, .Eta, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Zeta, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Gamma, .Iota, .Omega]
  ]
theorem v0_32_pair : verseCount .Greek v0_32 = 136 ∧ verseTotal .Greek v0_32 = 13460 := ⟨rfl, rfl⟩

/-- John 1:34 (Pym 53, 6756). -/
def v0_33 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Kappa, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_33_pair : verseCount .Greek v0_33 = 53 ∧ verseTotal .Greek v0_33 = 6756 := ⟨rfl, rfl⟩

/-- John 1:35 (Pym 54, 7001). -/
def v0_34 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Epsilon, .Pi, .Alpha, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Iota, .Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Iota],
    [.Omicron],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Upsilon, .Omicron]
  ]
theorem v0_34_pair : verseCount .Greek v0_34 = 54 ∧ verseTotal .Greek v0_34 = 7001 := ⟨rfl, rfl⟩

/-- John 1:36 (Pym 51, 5965). -/
def v0_35 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Beta, .Lambda, .Epsilon, .Psi, .Alpha, .SigmaFinal],
    [.Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Iota, .Delta, .Epsilon],
    [.Omicron],
    [.Alpha, .Mu, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_35_pair : verseCount .Greek v0_35 = 51 ∧ verseTotal .Greek v0_35 = 5965 := ⟨rfl, rfl⟩

/-- John 1:37 (Pym 57, 6710). -/
def v0_36 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Upsilon, .Omicron],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_36_pair : verseCount .Greek v0_36 = 57 ∧ verseTotal .Greek v0_36 = 6710 := ⟨rfl, rfl⟩

/-- John 1:38 (Pym 129, 12223). -/
def v0_37 : VerseOf .Greek := [
    [.Sigma, .Tau, .Rho, .Alpha, .Phi, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Alpha, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Iota],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Rho, .Alpha, .Beta, .Beta, .Iota],
    [.Omicron],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Mu, .Epsilon, .Theta, .Epsilon, .Rho, .Mu, .Eta, .Nu, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon],
    [.Pi, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_37_pair : verseCount .Greek v0_37 = 129 ∧ verseTotal .Greek v0_37 = 12223 := ⟨rfl, rfl⟩

/-- John 1:39 (Pym 97, 9238). -/
def v0_38 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Psi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Eta, .Lambda, .Theta, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Alpha, .Nu],
    [.Pi, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Mu, .Epsilon, .Iota, .Nu, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta, .Nu],
    [.Omega, .Rho, .Alpha],
    [.Eta, .Nu],
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon, .Kappa, .Alpha, .Tau, .Eta]
  ]
theorem v0_38_pair : verseCount .Greek v0_38 = 97 ∧ verseTotal .Greek v0_38 = 9238 := ⟨rfl, rfl⟩

/-- John 1:40 (Pym 86, 13634). -/
def v0_39 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Delta, .Upsilon, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_39_pair : verseCount .Greek v0_39 = 86 ∧ verseTotal .Greek v0_39 = 13634 := ⟨rfl, rfl⟩

/-- John 1:41 (Pym 103, 12137). -/
def v0_40 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Rho, .Iota, .Sigma, .Kappa, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Upsilon, .Rho, .Eta, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Epsilon, .Sigma, .Sigma, .Iota, .Alpha, .Nu],
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Epsilon, .Theta, .Epsilon, .Rho, .Mu, .Eta, .Nu, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_40_pair : verseCount .Greek v0_40 = 103 ∧ verseTotal .Greek v0_40 = 12137 := ⟨rfl, rfl⟩

/-- John 1:42 (Pym 101, 13298). -/
def v0_41 : VerseOf .Greek := [
    [.Eta, .Gamma, .Alpha, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Epsilon, .Mu, .Beta, .Lambda, .Epsilon, .Psi, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Sigma, .Upsilon],
    [.Epsilon, .Iota],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Sigma, .Upsilon],
    [.Kappa, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Eta],
    [.Kappa, .Eta, .Phi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Rho, .Mu, .Eta, .Nu, .Epsilon, .Upsilon, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v0_41_pair : verseCount .Greek v0_41 = 101 ∧ verseTotal .Greek v0_41 = 13298 := ⟨rfl, rfl⟩

/-- John 1:43 (Pym 91, 7111). -/
def v0_42 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Epsilon, .Pi, .Alpha, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Eta, .Theta, .Epsilon, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Iota, .Sigma, .Kappa, .Epsilon, .Iota],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Mu, .Omicron, .Iota]
  ]
theorem v0_42_pair : verseCount .Greek v0_42 = 91 ∧ verseTotal .Greek v0_42 = 7111 := ⟨rfl, rfl⟩

/-- John 1:44 (Pym 51, 4837). -/
def v0_43 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Beta, .Eta, .Theta, .Sigma, .Alpha, .Iota, .Delta, .Alpha],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Upsilon]
  ]
theorem v0_43_pair : verseCount .Greek v0_43 = 51 ∧ verseTotal .Greek v0_43 = 4837 := ⟨rfl, rfl⟩

/-- John 1:45 (Pym 115, 15032). -/
def v0_44 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Rho, .Iota, .Sigma, .Kappa, .Epsilon, .Iota],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Alpha, .Theta, .Alpha, .Nu, .Alpha, .Eta, .Lambda],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Nu],
    [.Epsilon, .Gamma, .Rho, .Alpha, .Psi, .Epsilon, .Nu],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Nu, .Omicron, .Mu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Eta, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Omega, .Sigma, .Eta, .Phi],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Nu, .Alpha, .Zeta, .Alpha, .Rho, .Epsilon, .Tau]
  ]
theorem v0_44_pair : verseCount .Greek v0_44 = 115 ∧ verseTotal .Greek v0_44 = 15032 := ⟨rfl, rfl⟩

/-- John 1:46 (Pym 78, 7436). -/
def v0_45 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Nu, .Alpha, .Theta, .Alpha, .Nu, .Alpha, .Eta, .Lambda],
    [.Epsilon, .Kappa],
    [.Nu, .Alpha, .Zeta, .Alpha, .Rho, .Epsilon, .Tau],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Tau, .Iota],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Epsilon]
  ]
theorem v0_45_pair : verseCount .Greek v0_45 = 78 ∧ verseTotal .Greek v0_45 = 7436 := ⟨rfl, rfl⟩

/-- John 1:47 (Pym 93, 9531). -/
def v0_46 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Alpha, .Theta, .Alpha, .Nu, .Alpha, .Eta, .Lambda],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Iota, .Delta, .Epsilon],
    [.Alpha, .Lambda, .Eta, .Theta, .Omega, .SigmaFinal],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda, .Iota, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omega],
    [.Delta, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_46_pair : verseCount .Greek v0_46 = 93 ∧ verseTotal .Greek v0_46 = 9531 := ⟨rfl, rfl⟩

/-- John 1:48 (Pym 104, 12039). -/
def v0_47 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Nu, .Alpha, .Theta, .Alpha, .Nu, .Alpha, .Eta, .Lambda],
    [.Pi, .Omicron, .Theta, .Epsilon, .Nu],
    [.Mu, .Epsilon],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Rho, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Epsilon],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .Nu],
    [.Phi, .Omega, .Nu, .Eta, .Sigma, .Alpha, .Iota],
    [.Omicron, .Nu, .Tau, .Alpha],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Upsilon, .Kappa, .Eta, .Nu],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Sigma, .Epsilon]
  ]
theorem v0_47_pair : verseCount .Greek v0_47 = 104 ∧ verseTotal .Greek v0_47 = 12039 := ⟨rfl, rfl⟩

/-- John 1:49 (Pym 62, 7200). -/
def v0_48 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Nu, .Alpha, .Theta, .Alpha, .Nu, .Alpha, .Eta, .Lambda],
    [.Rho, .Alpha, .Beta, .Beta, .Iota],
    [.Sigma, .Upsilon],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Sigma, .Upsilon],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda]
  ]
theorem v0_48_pair : verseCount .Greek v0_48 = 62 ∧ verseTotal .Greek v0_48 = 7200 := ⟨rfl, rfl⟩

/-- John 1:50 (Pym 85, 12179). -/
def v0_49 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Sigma, .Epsilon],
    [.Upsilon, .Pi, .Omicron, .Kappa, .Alpha, .Tau, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Kappa, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Psi, .Eta]
  ]
theorem v0_49_pair : verseCount .Greek v0_49 = 85 ∧ verseTotal .Greek v0_49 = 12179 := ⟨rfl, rfl⟩

/-- John 1:51 (Pym 123, 14566). -/
def v0_50 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Psi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Alpha, .Nu, .Epsilon, .Omega, .Gamma, .Omicron, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon]
  ]
theorem v0_50_pair : verseCount .Greek v0_50 = 123 ∧ verseTotal .Greek v0_50 = 14566 := ⟨rfl, rfl⟩

/-- John 2:1 (Pym 70, 5243). -/
def v0_51 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Tau, .Eta],
    [.Tau, .Rho, .Iota, .Tau, .Eta],
    [.Gamma, .Alpha, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Kappa, .Alpha, .Nu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Eta],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota]
  ]
theorem v0_51_pair : verseCount .Greek v0_51 = 70 ∧ verseTotal .Greek v0_51 = 5243 := ⟨rfl, rfl⟩

/-- John 2:2 (Pym 46, 3528). -/
def v0_52 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Lambda, .Eta, .Theta, .Eta],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Gamma, .Alpha, .Mu, .Omicron, .Nu]
  ]
theorem v0_52_pair : verseCount .Greek v0_52 = 46 ∧ verseTotal .Greek v0_52 = 3528 := ⟨rfl, rfl⟩

/-- John 2:3 (Pym 63, 7786). -/
def v0_53 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Iota, .Nu, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Eta],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Nu, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_53_pair : verseCount .Greek v0_53 = 63 ∧ verseTotal .Greek v0_53 = 7786 := ⟨rfl, rfl⟩

/-- John 2:4 (Pym 51, 5773). -/
def v0_54 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Iota],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Pi, .Omega],
    [.Eta, .Kappa, .Epsilon, .Iota],
    [.Eta],
    [.Omega, .Rho, .Alpha],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_54_pair : verseCount .Greek v0_54 = 51 ∧ verseTotal .Greek v0_54 = 5773 := ⟨rfl, rfl⟩

/-- John 2:5 (Pym 50, 4354). -/
def v0_55 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Eta],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Tau, .Iota],
    [.Alpha, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Eta],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Tau, .Epsilon]
  ]
theorem v0_55_pair : verseCount .Greek v0_55 = 50 ∧ verseTotal .Greek v0_55 = 4354 := ⟨rfl, rfl⟩

/-- John 2:6 (Pym 89, 9181). -/
def v0_56 : VerseOf .Greek := [
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Lambda, .Iota, .Theta, .Iota, .Nu, .Alpha, .Iota],
    [.Upsilon, .Delta, .Rho, .Iota, .Alpha, .Iota],
    [.Epsilon, .Xi],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Sigma, .Mu, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Alpha, .Iota],
    [.Chi, .Omega, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha],
    [.Mu, .Epsilon, .Tau, .Rho, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Delta, .Upsilon, .Omicron],
    [.Eta],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_56_pair : verseCount .Greek v0_56 = 89 ∧ verseTotal .Greek v0_56 = 9181 := ⟨rfl, rfl⟩

/-- John 2:7 (Pym 63, 7850). -/
def v0_57 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Gamma, .Epsilon, .Mu, .Iota, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Upsilon, .Delta, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Mu, .Iota, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Nu, .Omega]
  ]
theorem v0_57_pair : verseCount .Greek v0_57 = 63 ∧ verseTotal .Greek v0_57 = 7850 := ⟨rfl, rfl⟩

/-- John 2:8 (Pym 60, 6763). -/
def v0_58 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Lambda, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Nu, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Epsilon, .Rho, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omega],
    [.Alpha, .Rho, .Chi, .Iota, .Tau, .Rho, .Iota, .Kappa, .Lambda, .Iota, .Nu, .Omega],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Eta, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha, .Nu]
  ]
theorem v0_58_pair : verseCount .Greek v0_58 = 60 ∧ verseTotal .Greek v0_58 = 6763 := ⟨rfl, rfl⟩

/-- John 2:9 (Pym 134, 14927). -/
def v0_59 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Upsilon, .Sigma, .Alpha, .Tau, .Omicron],
    [.Omicron],
    [.Alpha, .Rho, .Chi, .Iota, .Tau, .Rho, .Iota, .Kappa, .Lambda, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Upsilon, .Delta, .Omega, .Rho],
    [.Omicron, .Iota, .Nu, .Omicron, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Epsilon, .Nu, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Delta, .Epsilon, .Iota],
    [.Pi, .Omicron, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .Iota],
    [.Eta, .Delta, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Eta, .Nu, .Tau, .Lambda, .Eta, .Kappa, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Upsilon, .Delta, .Omega, .Rho],
    [.Phi, .Omega, .Nu, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Upsilon, .Mu, .Phi, .Iota, .Omicron, .Nu],
    [.Omicron],
    [.Alpha, .Rho, .Chi, .Iota, .Tau, .Rho, .Iota, .Kappa, .Lambda, .Iota, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_59_pair : verseCount .Greek v0_59 = 134 ∧ verseTotal .Greek v0_59 = 14927 := ⟨rfl, rfl⟩

/-- John 2:10 (Pym 106, 13634). -/
def v0_60 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Omicron, .Iota, .Nu, .Omicron, .Nu],
    [.Tau, .Iota, .Theta, .Eta, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Mu, .Epsilon, .Theta, .Upsilon, .Sigma, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Sigma, .Sigma, .Omega],
    [.Sigma, .Upsilon],
    [.Tau, .Epsilon, .Tau, .Eta, .Rho, .Eta, .Kappa, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Omicron, .Iota, .Nu, .Omicron, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Iota]
  ]
theorem v0_60_pair : verseCount .Greek v0_60 = 106 ∧ verseTotal .Greek v0_60 = 13634 := ⟨rfl, rfl⟩

/-- John 2:11 (Pym 115, 13787). -/
def v0_61 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Rho, .Chi, .Eta, .Nu],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omega, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Alpha, .Nu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Sigma, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_61_pair : verseCount .Greek v0_61 = 115 ∧ verseTotal .Greek v0_61 = 13787 := ⟨rfl, rfl⟩

/-- John 2:12 (Pym 104, 9706). -/
def v0_62 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Beta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Phi, .Alpha, .Rho, .Nu, .Alpha, .Omicron, .Upsilon, .Mu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Mu, .Epsilon, .Iota, .Nu, .Alpha, .Nu],
    [.Omicron, .Upsilon],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal]
  ]
theorem v0_62_pair : verseCount .Greek v0_62 = 104 ∧ verseTotal .Greek v0_62 = 9706 := ⟨rfl, rfl⟩

/-- John 2:13 (Pym 56, 6643). -/
def v0_63 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .SigmaFinal],
    [.Eta, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Sigma, .Chi, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_63_pair : verseCount .Greek v0_63 = 56 ∧ verseTotal .Greek v0_63 = 6643 := ⟨rfl, rfl⟩

/-- John 2:14 (Pym 84, 10433). -/
def v0_64 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omega, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Beta, .Omicron, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Epsilon, .Rho, .Mu, .Alpha, .Tau, .Iota, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_64_pair : verseCount .Greek v0_64 = 84 ∧ verseTotal .Greek v0_64 = 10433 := ⟨rfl, rfl⟩

/-- John 2:15 (Pym 133, 15051). -/
def v0_65 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Phi, .Rho, .Alpha, .Gamma, .Epsilon, .Lambda, .Lambda, .Iota, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Sigma, .Chi, .Omicron, .Iota, .Nu, .Iota, .Omega, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Beta, .Omicron, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Omicron, .Lambda, .Lambda, .Upsilon, .Beta, .Iota, .Sigma, .Tau, .Omega, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Chi, .Epsilon, .Epsilon, .Nu],
    [.Tau, .Alpha],
    [.Kappa, .Epsilon, .Rho, .Mu, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Tau, .Rho, .Alpha, .Pi, .Epsilon, .Zeta, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Epsilon, .Nu]
  ]
theorem v0_65_pair : verseCount .Greek v0_65 = 133 ∧ verseTotal .Greek v0_65 = 15051 := ⟨rfl, rfl⟩

/-- John 2:16 (Pym 93, 10330). -/
def v0_66 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Pi, .Omega, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Rho, .Alpha, .Tau, .Epsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Nu, .Tau, .Epsilon, .Upsilon, .Theta, .Epsilon, .Nu],
    [.Mu, .Eta],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Epsilon, .Mu, .Pi, .Omicron, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_66_pair : verseCount .Greek v0_66 = 93 ∧ verseTotal .Greek v0_66 = 10330 := ⟨rfl, rfl⟩

/-- John 2:17 (Pym 73, 7085). -/
def v0_67 : VerseOf .Greek := [
    [.Epsilon, .Mu, .Nu, .Eta, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Zeta, .Eta, .Lambda, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Phi, .Alpha, .Gamma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Mu, .Epsilon]
  ]
theorem v0_67_pair : verseCount .Greek v0_67 = 73 ∧ verseTotal .Greek v0_67 = 7085 := ⟨rfl, rfl⟩

/-- John 2:18 (Pym 72, 6599). -/
def v0_68 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Delta, .Epsilon, .Iota, .Kappa, .Nu, .Upsilon, .Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_68_pair : verseCount .Greek v0_68 = 72 ∧ verseTotal .Greek v0_68 = 6599 := ⟨rfl, rfl⟩

/-- John 2:19 (Pym 75, 7854). -/
def v0_69 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Alpha, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Rho, .Iota, .Sigma, .Iota, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_69_pair : verseCount .Greek v0_69 = 75 ∧ verseTotal .Greek v0_69 = 7854 := ⟨rfl, rfl⟩

/-- John 2:20 (Pym 93, 7848). -/
def v0_70 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Epsilon, .Rho, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi],
    [.Epsilon, .Tau, .Epsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Theta, .Eta],
    [.Omicron],
    [.Nu, .Alpha, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Rho, .Iota, .Sigma, .Iota, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_70_pair : verseCount .Greek v0_70 = 93 ∧ verseTotal .Greek v0_70 = 7848 := ⟨rfl, rfl⟩

/-- John 2:21 (Pym 41, 5505). -/
def v0_71 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Alpha, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_71_pair : verseCount .Greek v0_71 = 41 ∧ verseTotal .Greek v0_71 = 5505 := ⟨rfl, rfl⟩

/-- John 2:22 (Pym 101, 11351). -/
def v0_72 : VerseOf .Greek := [
    [.Omicron, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Eta, .Gamma, .Epsilon, .Rho, .Theta, .Eta],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Epsilon, .Mu, .Nu, .Eta, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_72_pair : verseCount .Greek v0_72 = 101 ∧ verseTotal .Greek v0_72 = 11351 := ⟨rfl, rfl⟩

/-- John 2:23 (Pym 103, 13174). -/
def v0_73 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Eta, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Sigma, .Chi, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Omicron, .Rho, .Tau, .Eta],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omega, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Alpha],
    [.Epsilon, .Pi, .Omicron, .Iota, .Epsilon, .Iota]
  ]
theorem v0_73_pair : verseCount .Greek v0_73 = 103 ∧ verseTotal .Greek v0_73 = 13174 := ⟨rfl, rfl⟩

/-- John 2:24 (Pym 61, 8201). -/
def v0_74 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Iota, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v0_74_pair : verseCount .Greek v0_74 = 61 ∧ verseTotal .Greek v0_74 = 8201 := ⟨rfl, rfl⟩

/-- John 2:25 (Pym 81, 12101). -/
def v0_75 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Iota, .Chi, .Epsilon, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Sigma, .Eta],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Nu],
    [.Tau, .Iota],
    [.Eta, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega]
  ]
theorem v0_75_pair : verseCount .Greek v0_75 = 81 ∧ verseTotal .Greek v0_75 = 12101 := ⟨rfl, rfl⟩

/-- John 3:1 (Pym 60, 10474). -/
def v0_76 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omega, .Nu],
    [.Nu, .Iota, .Kappa, .Omicron, .Delta, .Eta, .Mu, .Omicron, .SigmaFinal],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Rho, .Chi, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu]
  ]
theorem v0_76_pair : verseCount .Greek v0_76 = 60 ∧ verseTotal .Greek v0_76 = 10474 := ⟨rfl, rfl⟩

/-- John 3:2 (Pym 140, 13977). -/
def v0_77 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Rho, .Alpha, .Beta, .Beta, .Iota],
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Nu],
    [.Alpha],
    [.Sigma, .Upsilon],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Eta],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_77_pair : verseCount .Greek v0_77 = 140 ∧ verseTotal .Greek v0_77 = 13977 := ⟨rfl, rfl⟩

/-- John 3:3 (Pym 95, 9017). -/
def v0_78 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Nu, .Eta, .Theta, .Eta],
    [.Alpha, .Nu, .Omega, .Theta, .Epsilon, .Nu],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_78_pair : verseCount .Greek v0_78 = 95 ∧ verseTotal .Greek v0_78 = 9017 := ⟨rfl, rfl⟩

/-- John 3:4 (Pym 125, 12482). -/
def v0_79 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Nu, .Iota, .Kappa, .Omicron, .Delta, .Eta, .Mu, .Omicron, .SigmaFinal],
    [.Pi, .Omega, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Nu, .Eta, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Rho, .Omega, .Nu],
    [.Omega, .Nu],
    [.Mu, .Eta],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Omicron, .Iota, .Lambda, .Iota, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Nu, .Nu, .Eta, .Theta, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v0_79_pair : verseCount .Greek v0_79 = 125 ∧ verseTotal .Greek v0_79 = 12482 := ⟨rfl, rfl⟩

/-- John 3:5 (Pym 104, 9097). -/
def v0_80 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Nu, .Eta, .Theta, .Eta],
    [.Epsilon, .Xi],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_80_pair : verseCount .Greek v0_80 = 104 ∧ verseTotal .Greek v0_80 = 9097 := ⟨rfl, rfl⟩

/-- John 3:6 (Pym 76, 6581). -/
def v0_81 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Gamma, .Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Xi],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Gamma, .Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_81_pair : verseCount .Greek v0_81 = 76 ∧ verseTotal .Greek v0_81 = 6581 := ⟨rfl, rfl⟩

/-- John 3:7 (Pym 44, 3551). -/
def v0_82 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Delta, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Nu, .Eta, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Nu, .Omega, .Theta, .Epsilon, .Nu]
  ]
theorem v0_82_pair : verseCount .Greek v0_82 = 44 ∧ verseTotal .Greek v0_82 = 3551 := ⟨rfl, rfl⟩

/-- John 3:8 (Pym 119, 13711). -/
def v0_83 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Pi, .Nu, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Gamma, .Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_83_pair : verseCount .Greek v0_83 = 119 ∧ verseTotal .Greek v0_83 = 13711 := ⟨rfl, rfl⟩

/-- John 3:9 (Pym 52, 5518). -/
def v0_84 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Nu, .Iota, .Kappa, .Omicron, .Delta, .Eta, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Omega, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v0_84_pair : verseCount .Greek v0_84 = 52 ∧ verseTotal .Greek v0_84 = 5518 := ⟨rfl, rfl⟩

/-- John 3:10 (Pym 69, 7948). -/
def v0_85 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Sigma, .Upsilon],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Omicron, .Upsilon],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_85_pair : verseCount .Greek v0_85 = 69 ∧ verseTotal .Greek v0_85 = 7948 := ⟨rfl, rfl⟩

/-- John 3:11 (Pym 88, 8394). -/
def v0_86 : VerseOf .Greek := [
    [.Alpha, .Mu, .Eta, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Omicron, .Upsilon],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Tau, .Epsilon]
  ]
theorem v0_86_pair : verseCount .Greek v0_86 = 88 ∧ verseTotal .Greek v0_86 = 8394 := ⟨rfl, rfl⟩

/-- John 3:12 (Pym 69, 8005). -/
def v0_87 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Pi, .Iota, .Gamma, .Epsilon, .Iota, .Alpha],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Iota, .Pi, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Epsilon, .Pi, .Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Iota, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Tau, .Epsilon]
  ]
theorem v0_87_pair : verseCount .Greek v0_87 = 69 ∧ verseTotal .Greek v0_87 = 8005 := ⟨rfl, rfl⟩

/-- John 3:13 (Pym 72, 7814). -/
def v0_88 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Beta, .Epsilon, .Beta, .Eta, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Omicron],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon]
  ]
theorem v0_88_pair : verseCount .Greek v0_88 = 72 ∧ verseTotal .Greek v0_88 = 7814 := ⟨rfl, rfl⟩

/-- John 3:14 (Pym 70, 14227). -/
def v0_89 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Upsilon, .Psi, .Omega, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Phi, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Rho, .Eta, .Mu, .Omega],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Upsilon, .Psi, .Omega, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Delta, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon]
  ]
theorem v0_89_pair : verseCount .Greek v0_89 = 70 ∧ verseTotal .Greek v0_89 = 14227 := ⟨rfl, rfl⟩

/-- John 3:15 (Pym 35, 6282). -/
def v0_90 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Chi, .Eta],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu]
  ]
theorem v0_90_pair : verseCount .Greek v0_90 = 35 ∧ verseTotal .Greek v0_90 = 6282 := ⟨rfl, rfl⟩

/-- John 3:16 (Pym 109, 13680). -/
def v0_91 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Omicron, .Nu, .Omicron, .Gamma, .Epsilon, .Nu, .Eta],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Alpha, .Pi, .Omicron, .Lambda, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Chi, .Eta],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu]
  ]
theorem v0_91_pair : verseCount .Greek v0_91 = 109 ∧ verseTotal .Greek v0_91 = 13680 := ⟨rfl, rfl⟩

/-- John 3:17 (Pym 80, 7762). -/
def v0_92 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Rho, .Iota, .Nu, .Eta],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Iota, .Nu, .Alpha],
    [.Sigma, .Omega, .Theta, .Eta],
    [.Omicron],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_92_pair : verseCount .Greek v0_92 = 80 ∧ verseTotal .Greek v0_92 = 7762 := ⟨rfl, rfl⟩

/-- John 3:18 (Pym 101, 12636). -/
def v0_93 : VerseOf .Greek := [
    [.Omicron],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Eta, .Delta, .Eta],
    [.Kappa, .Epsilon, .Kappa, .Rho, .Iota, .Tau, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Eta],
    [.Pi, .Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Gamma, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_93_pair : verseCount .Greek v0_93 = 101 ∧ verseTotal .Greek v0_93 = 12636 := ⟨rfl, rfl⟩

/-- John 3:19 (Pym 109, 13046). -/
def v0_94 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Kappa, .Rho, .Iota, .Sigma, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron],
    [.Phi, .Omega, .SigmaFinal],
    [.Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Kappa, .Omicron, .Tau, .Omicron, .SigmaFinal],
    [.Eta],
    [.Tau, .Omicron],
    [.Phi, .Omega, .SigmaFinal],
    [.Eta, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha]
  ]
theorem v0_94_pair : verseCount .Greek v0_94 = 109 ∧ verseTotal .Greek v0_94 = 13046 := ⟨rfl, rfl⟩

/-- John 3:20 (Pym 74, 11165). -/
def v0_95 : VerseOf .Greek := [
    [.Pi, .Alpha, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Phi, .Alpha, .Upsilon, .Lambda, .Alpha],
    [.Pi, .Rho, .Alpha, .Sigma, .Sigma, .Omega, .Nu],
    [.Mu, .Iota, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Phi, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Phi, .Omega, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Chi, .Theta, .Eta],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_95_pair : verseCount .Greek v0_95 = 74 ∧ verseTotal .Greek v0_95 = 11165 := ⟨rfl, rfl⟩

/-- John 3:21 (Pym 80, 10246). -/
def v0_96 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Omicron, .Iota, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Phi, .Omega, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Theta, .Epsilon, .Omega],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Iota, .Rho, .Gamma, .Alpha, .Sigma, .Mu, .Epsilon, .Nu, .Alpha]
  ]
theorem v0_96_pair : verseCount .Greek v0_96 = 80 ∧ verseTotal .Greek v0_96 = 10246 := ⟨rfl, rfl⟩

/-- John 3:22 (Pym 91, 8183). -/
def v0_97 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Delta, .Iota, .Epsilon, .Tau, .Rho, .Iota, .Beta, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Alpha, .Pi, .Tau, .Iota, .Zeta, .Epsilon, .Nu]
  ]
theorem v0_97_pair : verseCount .Greek v0_97 = 91 ∧ verseTotal .Greek v0_97 = 8183 := ⟨rfl, rfl⟩

/-- John 3:23 (Pym 91, 8261). -/
def v0_98 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Zeta, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Iota, .Nu, .Omega, .Nu],
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Lambda, .Epsilon, .Iota, .Mu],
    [.Omicron, .Tau, .Iota],
    [.Upsilon, .Delta, .Alpha, .Tau, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Eta, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Gamma, .Iota, .Nu, .Omicron, .Nu, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Alpha, .Pi, .Tau, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Omicron]
  ]
theorem v0_98_pair : verseCount .Greek v0_98 = 91 ∧ verseTotal .Greek v0_98 = 8261 := ⟨rfl, rfl⟩

/-- John 3:24 (Pym 40, 4695). -/
def v0_99 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Pi, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Eta, .Nu],
    [.Beta, .Epsilon, .Beta, .Lambda, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta, .Nu],
    [.Omicron],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal]
  ]
theorem v0_99_pair : verseCount .Greek v0_99 = 40 ∧ verseTotal .Greek v0_99 = 4695 := ⟨rfl, rfl⟩

/-- John 3:25 (Pym 62, 7812). -/
def v0_100 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Omicron, .Upsilon, .Nu],
    [.Zeta, .Eta, .Tau, .Eta, .Sigma, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Sigma, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_100_pair : verseCount .Greek v0_100 = 62 ∧ verseTotal .Greek v0_100 = 7812 := ⟨rfl, rfl⟩

/-- John 3:26 (Pym 123, 14048). -/
def v0_101 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Rho, .Alpha, .Beta, .Beta, .Iota],
    [.Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Omicron, .Rho, .Delta, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Omega],
    [.Sigma, .Upsilon],
    [.Mu, .Epsilon, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Kappa, .Alpha, .SigmaFinal],
    [.Iota, .Delta, .Epsilon],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Zeta, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_101_pair : verseCount .Greek v0_101 = 123 ∧ verseTotal .Greek v0_101 = 14048 := ⟨rfl, rfl⟩

/-- John 3:27 (Pym 86, 8599). -/
def v0_102 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Eta],
    [.Delta, .Epsilon, .Delta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon]
  ]
theorem v0_102_pair : verseCount .Greek v0_102 = 86 ∧ verseTotal .Greek v0_102 = 8599 := ⟨rfl, rfl⟩

/-- John 3:28 (Pym 87, 8932). -/
def v0_103 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Alpha, .Lambda, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Upsilon]
  ]
theorem v0_103_pair : verseCount .Greek v0_103 = 87 ∧ verseTotal .Greek v0_103 = 8932 := ⟨rfl, rfl⟩

/-- John 3:29 (Pym 123, 20904). -/
def v0_104 : VerseOf .Greek := [
    [.Omicron],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Nu, .Upsilon, .Mu, .Phi, .Eta, .Nu],
    [.Nu, .Upsilon, .Mu, .Phi, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Phi, .Iota, .Lambda, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Upsilon, .Mu, .Phi, .Iota, .Omicron, .Upsilon],
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Chi, .Alpha, .Rho, .Alpha],
    [.Chi, .Alpha, .Iota, .Rho, .Epsilon, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Upsilon, .Mu, .Phi, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Omicron, .Upsilon, .Nu],
    [.Eta],
    [.Chi, .Alpha, .Rho, .Alpha],
    [.Eta],
    [.Epsilon, .Mu, .Eta],
    [.Pi, .Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Tau, .Alpha, .Iota]
  ]
theorem v0_104_pair : verseCount .Greek v0_104 = 123 ∧ verseTotal .Greek v0_104 = 20904 := ⟨rfl, rfl⟩

/-- John 3:30 (Pym 34, 2191). -/
def v0_105 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Nu],
    [.Delta, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Xi, .Alpha, .Nu, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Mu, .Epsilon],
    [.Delta, .Epsilon],
    [.Epsilon, .Lambda, .Alpha, .Tau, .Tau, .Omicron, .Upsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v0_105_pair : verseCount .Greek v0_105 = 34 ∧ verseTotal .Greek v0_105 = 2191 := ⟨rfl, rfl⟩

/-- John 3:31 (Pym 110, 14609). -/
def v0_106 : VerseOf .Greek := [
    [.Omicron],
    [.Alpha, .Nu, .Omega, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Nu, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Omega, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Omicron],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Nu, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_106_pair : verseCount .Greek v0_106 = 110 ∧ verseTotal .Greek v0_106 = 14609 := ⟨rfl, rfl⟩

/-- John 3:32 (Pym 65, 7321). -/
def v0_107 : VerseOf .Greek := [
    [.Omicron],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota]
  ]
theorem v0_107_pair : verseCount .Greek v0_107 = 65 ∧ verseTotal .Greek v0_107 = 7321 := ⟨rfl, rfl⟩

/-- John 3:33 (Pym 52, 6113). -/
def v0_108 : VerseOf .Greek := [
    [.Omicron],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha, .Nu],
    [.Epsilon, .Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .Sigma, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Eta, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_108_pair : verseCount .Greek v0_108 = 52 ∧ verseTotal .Greek v0_108 = 6113 := ⟨rfl, rfl⟩

/-- John 3:34 (Pym 68, 6883). -/
def v0_109 : VerseOf .Greek := [
    [.Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Alpha],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Kappa],
    [.Mu, .Epsilon, .Tau, .Rho, .Omicron, .Upsilon],
    [.Delta, .Iota, .Delta, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha]
  ]
theorem v0_109_pair : verseCount .Greek v0_109 = 68 ∧ verseTotal .Greek v0_109 = 6883 := ⟨rfl, rfl⟩

/-- John 3:35 (Pym 47, 5205). -/
def v0_110 : VerseOf .Greek := [
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Chi, .Epsilon, .Iota, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_110_pair : verseCount .Greek v0_110 = 47 ∧ verseTotal .Greek v0_110 = 5205 := ⟨rfl, rfl⟩

/-- John 3:36 (Pym 89, 13861). -/
def v0_111 : VerseOf .Greek := [
    [.Omicron],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Iota, .Theta, .Omega, .Nu],
    [.Tau, .Omega],
    [.Upsilon, .Iota, .Omega],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Psi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Eta],
    [.Omicron, .Rho, .Gamma, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_111_pair : verseCount .Greek v0_111 = 89 ∧ verseTotal .Greek v0_111 = 13861 := ⟨rfl, rfl⟩

/-- John 4:1 (Pym 85, 9468). -/
def v0_112 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Gamma, .Nu, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu, .Alpha, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Zeta, .Epsilon, .Iota],
    [.Eta],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal]
  ]
theorem v0_112_pair : verseCount .Greek v0_112 = 85 ∧ verseTotal .Greek v0_112 = 9468 := ⟨rfl, rfl⟩

/-- John 4:2 (Pym 48, 4909). -/
def v0_113 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota, .Tau, .Omicron, .Iota, .Gamma, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Beta, .Alpha, .Pi, .Tau, .Iota, .Zeta, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_113_pair : verseCount .Greek v0_113 = 48 ∧ verseTotal .Greek v0_113 = 4909 := ⟨rfl, rfl⟩

/-- John 4:3 (Pym 47, 2582). -/
def v0_114 : VerseOf .Greek := [
    [.Alpha, .Phi, .Eta, .Kappa, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .Nu]
  ]
theorem v0_114_pair : verseCount .Greek v0_114 = 47 ∧ verseTotal .Greek v0_114 = 2582 := ⟨rfl, rfl⟩

/-- John 4:4 (Pym 36, 2879). -/
def v0_115 : VerseOf .Greek := [
    [.Epsilon, .Delta, .Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Epsilon, .Rho, .Chi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Mu, .Alpha, .Rho, .Epsilon, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_115_pair : verseCount .Greek v0_115 = 36 ∧ verseTotal .Greek v0_115 = 2879 := ⟨rfl, rfl⟩

/-- John 4:5 (Pym 89, 15708). -/
def v0_116 : VerseOf .Greek := [
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Mu, .Alpha, .Rho, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Sigma, .Upsilon, .Chi, .Alpha, .Rho],
    [.Pi, .Lambda, .Eta, .Sigma, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Omega, .Rho, .Iota, .Omicron, .Upsilon],
    [.Omicron],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta],
    [.Tau, .Omega],
    [.Iota, .Omega, .Sigma, .Eta, .Phi],
    [.Tau, .Omega],
    [.Upsilon, .Iota, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_116_pair : verseCount .Greek v0_116 = 89 ∧ verseTotal .Greek v0_116 = 15708 := ⟨rfl, rfl⟩

/-- John 4:6 (Pym 89, 10647). -/
def v0_117 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Pi, .Eta, .Gamma, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta],
    [.Omicron],
    [.Omicron, .Upsilon, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Epsilon, .Kappa, .Omicron, .Pi, .Iota, .Alpha, .Kappa, .Omega, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Delta, .Omicron, .Iota, .Pi, .Omicron, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Epsilon, .Zeta, .Epsilon, .Tau, .Omicron],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Pi, .Eta, .Gamma, .Eta],
    [.Omega, .Rho, .Alpha],
    [.Eta, .Nu],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Kappa, .Tau, .Eta]
  ]
theorem v0_117_pair : verseCount .Greek v0_117 = 89 ∧ verseTotal .Greek v0_117 = 10647 := ⟨rfl, rfl⟩

/-- John 4:7 (Pym 63, 6736). -/
def v0_118 : VerseOf .Greek := [
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Mu, .Alpha, .Rho, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Lambda, .Eta, .Sigma, .Alpha, .Iota],
    [.Upsilon, .Delta, .Omega, .Rho],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Pi, .Epsilon, .Iota, .Nu]
  ]
theorem v0_118_pair : verseCount .Greek v0_118 = 63 ∧ verseTotal .Greek v0_118 = 6736 := ⟨rfl, rfl⟩

/-- John 4:8 (Pym 60, 6033). -/
def v0_119 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Rho, .Omicron, .Phi, .Alpha, .SigmaFinal],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha, .Sigma, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_119_pair : verseCount .Greek v0_119 = 60 ∧ verseTotal .Greek v0_119 = 6033 := ⟨rfl, rfl⟩

/-- John 4:9 (Pym 116, 15119). -/
def v0_120 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Eta],
    [.Sigma, .Alpha, .Mu, .Alpha, .Rho, .Iota, .Tau, .Iota, .SigmaFinal],
    [.Pi, .Omega, .SigmaFinal],
    [.Sigma, .Upsilon],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Omega, .Nu],
    [.Pi, .Alpha, .Rho],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Iota, .Nu],
    [.Alpha, .Iota, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Sigma, .Alpha, .Mu, .Alpha, .Rho, .Iota, .Tau, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Sigma, .Upsilon, .Gamma, .Chi, .Rho, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Sigma, .Alpha, .Mu, .Alpha, .Rho, .Iota, .Tau, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v0_120_pair : verseCount .Greek v0_120 = 116 ∧ verseTotal .Greek v0_120 = 15119 := ⟨rfl, rfl⟩

/-- John 4:10 (Pym 115, 13304). -/
def v0_121 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Iota],
    [.Eta, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omega, .Rho, .Epsilon, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Delta, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Pi, .Epsilon, .Iota, .Nu],
    [.Sigma, .Upsilon],
    [.Alpha, .Nu],
    [.Eta, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Upsilon, .Delta, .Omega, .Rho],
    [.Zeta, .Omega, .Nu]
  ]
theorem v0_121_pair : verseCount .Greek v0_121 = 115 ∧ verseTotal .Greek v0_121 = 13304 := ⟨rfl, rfl⟩

/-- John 4:11 (Pym 78, 11122). -/
def v0_122 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Alpha, .Nu, .Tau, .Lambda, .Eta, .Mu, .Alpha],
    [.Epsilon, .Chi, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Phi, .Rho, .Epsilon, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Beta, .Alpha, .Theta, .Upsilon],
    [.Pi, .Omicron, .Theta, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Upsilon, .Delta, .Omega, .Rho],
    [.Tau, .Omicron],
    [.Zeta, .Omega, .Nu]
  ]
theorem v0_122_pair : verseCount .Greek v0_122 = 78 ∧ verseTotal .Greek v0_122 = 11122 := ⟨rfl, rfl⟩

/-- John 4:12 (Pym 101, 13324). -/
def v0_123 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Sigma, .Upsilon],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omega, .Nu],
    [.Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Phi, .Rho, .Epsilon, .Alpha, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Theta, .Rho, .Epsilon, .Mu, .Mu, .Alpha, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_123_pair : verseCount .Greek v0_123 = 101 ∧ verseTotal .Greek v0_123 = 13324 := ⟨rfl, rfl⟩

/-- John 4:13 (Pym 64, 7770). -/
def v0_124 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Pi, .Iota, .Nu, .Omega, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Psi, .Eta, .Sigma, .Epsilon, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu]
  ]
theorem v0_124_pair : verseCount .Greek v0_124 = 64 ∧ verseTotal .Greek v0_124 = 7770 := ⟨rfl, rfl⟩

/-- John 4:14 (Pym 121, 20818). -/
def v0_125 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Delta],
    [.Alpha, .Nu],
    [.Pi, .Iota, .Eta],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Omega, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Delta, .Iota, .Psi, .Eta, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron],
    [.Upsilon, .Delta, .Omega, .Rho],
    [.Omicron],
    [.Delta, .Omega, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Gamma, .Epsilon, .Nu, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Eta, .Gamma, .Eta],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu]
  ]
theorem v0_125_pair : verseCount .Greek v0_125 = 121 ∧ verseTotal .Greek v0_125 = 20818 := ⟨rfl, rfl⟩

/-- John 4:15 (Pym 76, 9306). -/
def v0_126 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Delta, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Upsilon, .Delta, .Omega, .Rho],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Delta, .Iota, .Psi, .Omega],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Delta, .Iota, .Epsilon, .Rho, .Chi, .Omega, .Mu, .Alpha, .Iota],
    [.Epsilon, .Nu, .Theta, .Alpha, .Delta, .Epsilon],
    [.Alpha, .Nu, .Tau, .Lambda, .Epsilon, .Iota, .Nu]
  ]
theorem v0_126_pair : verseCount .Greek v0_126 = 76 ∧ verseTotal .Greek v0_126 = 9306 := ⟨rfl, rfl⟩

/-- John 4:16 (Pym 45, 4329). -/
def v0_127 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon],
    [.Phi, .Omega, .Nu, .Eta, .Sigma, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Epsilon],
    [.Epsilon, .Nu, .Theta, .Alpha, .Delta, .Epsilon]
  ]
theorem v0_127_pair : verseCount .Greek v0_127 = 45 ∧ verseTotal .Greek v0_127 = 4329 := ⟨rfl, rfl⟩

/-- John 4:17 (Pym 76, 9933). -/
def v0_128 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omega],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omega]
  ]
theorem v0_128_pair : verseCount .Greek v0_128 = 76 ∧ verseTotal .Greek v0_128 = 9933 := ⟨rfl, rfl⟩

/-- John 4:18 (Pym 65, 7002). -/
def v0_129 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Sigma, .Chi, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Omicron, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Rho, .Eta, .Kappa, .Alpha, .SigmaFinal]
  ]
theorem v0_129_pair : verseCount .Greek v0_129 = 65 ∧ verseTotal .Greek v0_129 = 7002 := ⟨rfl, rfl⟩

/-- John 4:19 (Pym 39, 6533). -/
def v0_130 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Theta, .Epsilon, .Omega, .Rho, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Sigma, .Upsilon]
  ]
theorem v0_130_pair : verseCount .Greek v0_130 = 39 ∧ verseTotal .Greek v0_130 = 6533 := ⟨rfl, rfl⟩

/-- John 4:20 (Pym 97, 11716). -/
def v0_131 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Rho, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Tau, .Omicron, .Pi, .Omicron, .SigmaFinal],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Epsilon, .Iota, .Nu],
    [.Delta, .Epsilon, .Iota]
  ]
theorem v0_131_pair : verseCount .Greek v0_131 = 97 ∧ verseTotal .Greek v0_131 = 11716 := ⟨rfl, rfl⟩

/-- John 4:21 (Pym 101, 15030). -/
def v0_132 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon],
    [.Mu, .Omicron, .Iota],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omega, .Rho, .Alpha],
    [.Omicron, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Rho, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Tau, .Rho, .Iota]
  ]
theorem v0_132_pair : verseCount .Greek v0_132 = 101 ∧ verseTotal .Greek v0_132 = 15030 := ⟨rfl, rfl⟩

/-- John 4:22 (Pym 80, 9735). -/
def v0_133 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Omicron],
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Eta],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_133_pair : verseCount .Greek v0_133 = 80 ∧ verseTotal .Greek v0_133 = 9735 := ⟨rfl, rfl⟩

/-- John 4:23 (Pym 138, 16023). -/
def v0_134 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omega, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Tau, .Epsilon],
    [.Omicron, .Iota],
    [.Alpha, .Lambda, .Eta, .Theta, .Iota, .Nu, .Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Tau, .Rho, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_134_pair : verseCount .Greek v0_134 = 138 ∧ verseTotal .Greek v0_134 = 16023 := ⟨rfl, rfl⟩

/-- John 4:24 (Pym 69, 6733). -/
def v0_135 : VerseOf .Greek := [
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Delta, .Epsilon, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Epsilon, .Iota, .Nu]
  ]
theorem v0_135_pair : verseCount .Greek v0_135 = 69 ∧ verseTotal .Greek v0_135 = 6733 := ⟨rfl, rfl⟩

/-- John 4:25 (Pym 86, 7670). -/
def v0_136 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Epsilon, .Sigma, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Epsilon, .Lambda, .Theta, .Eta],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Eta, .Mu, .Iota, .Nu],
    [.Alpha, .Pi, .Alpha, .Nu, .Tau, .Alpha]
  ]
theorem v0_136_pair : verseCount .Greek v0_136 = 86 ∧ verseTotal .Greek v0_136 = 7670 := ⟨rfl, rfl⟩

/-- John 4:26 (Pym 32, 3854). -/
def v0_137 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Omicron],
    [.Lambda, .Alpha, .Lambda, .Omega, .Nu],
    [.Sigma, .Omicron, .Iota]
  ]
theorem v0_137_pair : verseCount .Greek v0_137 = 32 ∧ verseTotal .Greek v0_137 = 3854 := ⟨rfl, rfl⟩

/-- John 4:27 (Pym 105, 9891). -/
def v0_138 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Eta, .Lambda, .Theta, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Zeta, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Nu, .Tau, .Omicron, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Iota],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Eta],
    [.Tau, .Iota],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_138_pair : verseCount .Greek v0_138 = 105 ∧ verseTotal .Greek v0_138 = 9891 := ⟨rfl, rfl⟩

/-- John 4:28 (Pym 70, 6416). -/
def v0_139 : VerseOf .Greek := [
    [.Alpha, .Phi, .Eta, .Kappa, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Upsilon, .Delta, .Rho, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_139_pair : verseCount .Greek v0_139 = 70 ∧ verseTotal .Greek v0_139 = 6416 := ⟨rfl, rfl⟩

/-- John 4:29 (Pym 64, 7278). -/
def v0_140 : VerseOf .Greek := [
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon],
    [.Iota, .Delta, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon],
    [.Mu, .Omicron, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Omicron, .Sigma, .Alpha],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha],
    [.Mu, .Eta, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_140_pair : verseCount .Greek v0_140 = 64 ∧ verseTotal .Greek v0_140 = 7278 := ⟨rfl, rfl⟩

/-- John 4:30 (Pym 37, 4450). -/
def v0_141 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Chi, .Omicron, .Nu, .Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_141_pair : verseCount .Greek v0_141 = 37 ∧ verseTotal .Greek v0_141 = 4450 := ⟨rfl, rfl⟩

/-- John 4:31 (Pym 47, 6576). -/
def v0_142 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Mu, .Epsilon, .Tau, .Alpha, .Xi, .Upsilon],
    [.Eta, .Rho, .Omega, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Rho, .Alpha, .Beta, .Beta, .Iota],
    [.Phi, .Alpha, .Gamma, .Epsilon]
  ]
theorem v0_142_pair : verseCount .Greek v0_142 = 47 ∧ verseTotal .Greek v0_142 = 6576 := ⟨rfl, rfl⟩

/-- John 4:32 (Pym 48, 6747). -/
def v0_143 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Beta, .Rho, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Chi, .Omega],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Eta, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon]
  ]
theorem v0_143_pair : verseCount .Greek v0_143 = 48 ∧ verseTotal .Greek v0_143 = 6747 := ⟨rfl, rfl⟩

/-- John 4:33 (Pym 52, 5120). -/
def v0_144 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Eta, .Nu, .Epsilon, .Gamma, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu]
  ]
theorem v0_144_pair : verseCount .Greek v0_144 = 52 ∧ verseTotal .Greek v0_144 = 5120 := ⟨rfl, rfl⟩

/-- John 4:34 (Pym 86, 11568). -/
def v0_145 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Mu, .Omicron, .Nu],
    [.Beta, .Rho, .Omega, .Mu, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omega, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu]
  ]
theorem v0_145_pair : verseCount .Greek v0_145 = 86 ∧ verseTotal .Greek v0_145 = 11568 := ⟨rfl, rfl⟩

/-- John 4:35 (Pym 138, 16795). -/
def v0_146 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Chi],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Tau, .Iota],
    [.Tau, .Epsilon, .Tau, .Rho, .Alpha, .Mu, .Eta, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Rho, .Iota, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Pi, .Alpha, .Rho, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Alpha, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Omega, .Rho, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Lambda, .Epsilon, .Upsilon, .Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Rho, .Iota, .Sigma, .Mu, .Omicron, .Nu],
    [.Eta, .Delta, .Eta]
  ]
theorem v0_146_pair : verseCount .Greek v0_146 = 138 ∧ verseTotal .Greek v0_146 = 16795 := ⟨rfl, rfl⟩

/-- John 4:36 (Pym 83, 8418). -/
def v0_147 : VerseOf .Greek := [
    [.Omicron],
    [.Theta, .Epsilon, .Rho, .Iota, .Zeta, .Omega, .Nu],
    [.Mu, .Iota, .Sigma, .Theta, .Omicron, .Nu],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Omicron],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Omega, .Nu],
    [.Omicron, .Mu, .Omicron, .Upsilon],
    [.Chi, .Alpha, .Iota, .Rho, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Rho, .Iota, .Zeta, .Omega, .Nu]
  ]
theorem v0_147_pair : verseCount .Greek v0_147 = 83 ∧ verseTotal .Greek v0_147 = 8418 := ⟨rfl, rfl⟩

/-- John 4:37 (Pym 66, 7419). -/
def v0_148 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Rho, .Iota, .Zeta, .Omega, .Nu]
  ]
theorem v0_148_pair : verseCount .Greek v0_148 = 66 ∧ verseTotal .Greek v0_148 = 7419 := ⟨rfl, rfl⟩

/-- John 4:38 (Pym 97, 9397). -/
def v0_149 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Theta, .Epsilon, .Rho, .Iota, .Zeta, .Epsilon, .Iota, .Nu],
    [.Omicron],
    [.Omicron, .Upsilon, .Chi],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Epsilon, .Kappa, .Omicron, .Pi, .Iota, .Alpha, .Kappa, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota],
    [.Kappa, .Epsilon, .Kappa, .Omicron, .Pi, .Iota, .Alpha, .Kappa, .Alpha, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Pi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Alpha, .Tau, .Epsilon]
  ]
theorem v0_149_pair : verseCount .Greek v0_149 = 97 ∧ verseTotal .Greek v0_149 = 9397 := ⟨rfl, rfl⟩

/-- John 4:39 (Pym 113, 12450). -/
def v0_150 : VerseOf .Greek := [
    [.Epsilon, .Kappa],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Alpha, .Mu, .Alpha, .Rho, .Iota, .Tau, .Omega, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Alpha],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha]
  ]
theorem v0_150_pair : verseCount .Greek v0_150 = 113 ∧ verseTotal .Greek v0_150 = 12450 := ⟨rfl, rfl⟩

/-- John 4:40 (Pym 79, 8922). -/
def v0_151 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Sigma, .Alpha, .Mu, .Alpha, .Rho, .Iota, .Tau, .Alpha, .Iota],
    [.Eta, .Rho, .Omega, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Mu, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Epsilon, .Iota, .Nu, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Delta, .Upsilon, .Omicron],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal]
  ]
theorem v0_151_pair : verseCount .Greek v0_151 = 79 ∧ verseTotal .Greek v0_151 = 8922 := ⟨rfl, rfl⟩

/-- John 4:41 (Pym 41, 4916). -/
def v0_152 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_152_pair : verseCount .Greek v0_152 = 41 ∧ verseTotal .Greek v0_152 = 4916 := ⟨rfl, rfl⟩

/-- John 4:42 (Pym 112, 11760). -/
def v0_153 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Tau, .Epsilon],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Eta, .Nu],
    [.Lambda, .Alpha, .Lambda, .Iota, .Alpha, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Kappa, .Eta, .Kappa, .Omicron, .Alpha, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Omega, .SigmaFinal],
    [.Omicron],
    [.Sigma, .Omega, .Tau, .Eta, .Rho],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_153_pair : verseCount .Greek v0_153 = 112 ∧ verseTotal .Greek v0_153 = 11760 := ⟨rfl, rfl⟩

/-- John 4:43 (Pym 47, 2664). -/
def v0_154 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Delta, .Upsilon, .Omicron],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .Nu]
  ]
theorem v0_154_pair : verseCount .Greek v0_154 = 47 ∧ verseTotal .Greek v0_154 = 2664 := ⟨rfl, rfl⟩

/-- John 4:44 (Pym 63, 7229). -/
def v0_155 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Iota, .Delta, .Iota, .Alpha],
    [.Pi, .Alpha, .Tau, .Rho, .Iota, .Delta, .Iota],
    [.Tau, .Iota, .Mu, .Eta, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Epsilon, .Iota]
  ]
theorem v0_155_pair : verseCount .Greek v0_155 = 63 ∧ verseTotal .Greek v0_155 = 7229 := ⟨rfl, rfl⟩

/-- John 4:45 (Pym 126, 10194). -/
def v0_156 : VerseOf .Greek := [
    [.Omicron, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .Nu],
    [.Epsilon, .Delta, .Epsilon, .Xi, .Alpha, .Nu, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Omicron, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Sigma, .Alpha],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Omicron, .Rho, .Tau, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Omicron, .Rho, .Tau, .Eta, .Nu]
  ]
theorem v0_156_pair : verseCount .Greek v0_156 = 126 ∧ verseTotal .Greek v0_156 = 10194 := ⟨rfl, rfl⟩

/-- John 4:46 (Pym 101, 9091). -/
def v0_157 : VerseOf .Greek := [
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Nu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Upsilon, .Delta, .Omega, .Rho],
    [.Omicron, .Iota, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Eta, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Kappa, .Alpha, .Phi, .Alpha, .Rho, .Nu, .Alpha, .Omicron, .Upsilon, .Mu]
  ]
theorem v0_157_pair : verseCount .Greek v0_157 = 101 ∧ verseTotal .Greek v0_157 = 9091 := ⟨rfl, rfl⟩

/-- John 4:47 (Pym 129, 11725). -/
def v0_158 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .Nu],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Omega, .Tau, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Sigma, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Eta, .Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Pi, .Omicron, .Theta, .Nu, .Eta, .Sigma, .Kappa, .Epsilon, .Iota, .Nu]
  ]
theorem v0_158_pair : verseCount .Greek v0_158 = 129 ∧ verseTotal .Greek v0_158 = 11725 := ⟨rfl, rfl⟩

/-- John 4:48 (Pym 63, 6358). -/
def v0_159 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Epsilon, .Rho, .Alpha, .Tau, .Alpha],
    [.Iota, .Delta, .Eta, .Tau, .Epsilon],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Eta, .Tau, .Epsilon]
  ]
theorem v0_159_pair : verseCount .Greek v0_159 = 63 ∧ verseTotal .Greek v0_159 = 6358 := ⟨rfl, rfl⟩

/-- John 4:49 (Pym 62, 4444). -/
def v0_160 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Eta, .Theta, .Iota],
    [.Pi, .Rho, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_160_pair : verseCount .Greek v0_160 = 62 ∧ verseTotal .Greek v0_160 = 4444 := ⟨rfl, rfl⟩

/-- John 4:50 (Pym 88, 13505). -/
def v0_161 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Upsilon],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Zeta, .Eta],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Tau, .Omicron]
  ]
theorem v0_161_pair : verseCount .Greek v0_161 = 88 ∧ verseTotal .Greek v0_161 = 13505 := ⟨rfl, rfl⟩

/-- John 4:51 (Pym 72, 9298). -/
def v0_162 : VerseOf .Greek := [
    [.Eta, .Delta, .Eta],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Iota],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Eta, .Nu, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Zeta, .Eta]
  ]
theorem v0_162_pair : verseCount .Greek v0_162 = 72 ∧ verseTotal .Greek v0_162 = 9298 := ⟨rfl, rfl⟩

/-- John 4:52 (Pym 93, 13904). -/
def v0_163 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Upsilon, .Theta, .Epsilon, .Tau, .Omicron],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Omega, .Rho, .Alpha, .Nu],
    [.Pi, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Eta],
    [.Kappa, .Omicron, .Mu, .Psi, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Chi, .Epsilon, .Nu],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Chi, .Theta, .Epsilon, .SigmaFinal],
    [.Omega, .Rho, .Alpha, .Nu],
    [.Epsilon, .Beta, .Delta, .Omicron, .Mu, .Eta, .Nu],
    [.Alpha, .Phi, .Eta, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Pi, .Upsilon, .Rho, .Epsilon, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_163_pair : verseCount .Greek v0_163 = 93 ∧ verseTotal .Greek v0_163 = 13904 := ⟨rfl, rfl⟩

/-- John 4:53 (Pym 91, 11417). -/
def v0_164 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Nu, .Omega],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Tau, .Eta],
    [.Omega, .Rho, .Alpha],
    [.Epsilon, .Nu],
    [.Eta],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Zeta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Lambda, .Eta]
  ]
theorem v0_164_pair : verseCount .Greek v0_164 = 91 ∧ verseTotal .Greek v0_164 = 11417 := ⟨rfl, rfl⟩

/-- John 4:54 (Pym 75, 6855). -/
def v0_165 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .Nu]
  ]
theorem v0_165_pair : verseCount .Greek v0_165 = 75 ∧ verseTotal .Greek v0_165 = 6855 := ⟨rfl, rfl⟩

/-- John 5:1 (Pym 54, 6510). -/
def v0_166 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Eta, .Nu],
    [.Epsilon, .Omicron, .Rho, .Tau, .Eta],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha]
  ]
theorem v0_166_pair : verseCount .Greek v0_166 = 54 ∧ verseTotal .Greek v0_166 = 6510 := ⟨rfl, rfl⟩

/-- John 5:2 (Pym 92, 7746). -/
def v0_167 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Iota, .Kappa, .Eta],
    [.Kappa, .Omicron, .Lambda, .Upsilon, .Mu, .Beta, .Eta, .Theta, .Rho, .Alpha],
    [.Eta],
    [.Epsilon, .Pi, .Iota, .Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Eta],
    [.Epsilon, .Beta, .Rho, .Alpha, .Iota, .Sigma, .Tau, .Iota],
    [.Beta, .Eta, .Theta, .Epsilon, .Sigma, .Delta, .Alpha],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Sigma, .Tau, .Omicron, .Alpha, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha]
  ]
theorem v0_167_pair : verseCount .Greek v0_167 = 92 ∧ verseTotal .Greek v0_167 = 7746 := ⟨rfl, rfl⟩

/-- John 5:3 (Pym 54, 10858). -/
def v0_168 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Kappa, .Epsilon, .Iota, .Tau, .Omicron],
    [.Pi, .Lambda, .Eta, .Theta, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omega, .Nu],
    [.Chi, .Omega, .Lambda, .Omega, .Nu],
    [.Xi, .Eta, .Rho, .Omega, .Nu]
  ]
theorem v0_168_pair : verseCount .Greek v0_168 = 54 ∧ verseTotal .Greek v0_168 = 10858 := ⟨rfl, rfl⟩

/-- John 5:5 (Pym 56, 7552). -/
def v0_169 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Tau, .Rho, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Omicron, .Kappa, .Tau, .Omega],
    [.Epsilon, .Tau, .Eta],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_169_pair : verseCount .Greek v0_169 = 56 ∧ verseTotal .Greek v0_169 = 7552 := ⟨rfl, rfl⟩

/-- John 5:6 (Pym 86, 9645). -/
def v0_170 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Iota, .Delta, .Omega, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Omicron, .Lambda, .Upsilon, .Nu],
    [.Eta, .Delta, .Eta],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Gamma, .Iota, .Eta, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v0_170_pair : verseCount .Greek v0_170 = 86 ∧ verseTotal .Greek v0_170 = 9645 := ⟨rfl, rfl⟩

/-- John 5:7 (Pym 119, 15067). -/
def v0_171 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Omega, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Tau, .Alpha, .Rho, .Alpha, .Chi, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Upsilon, .Delta, .Omega, .Rho],
    [.Beta, .Alpha, .Lambda, .Eta],
    [.Mu, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Omicron, .Lambda, .Upsilon, .Mu, .Beta, .Eta, .Theta, .Rho, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Omega],
    [.Delta, .Epsilon],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Alpha, .Lambda, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Epsilon, .Iota]
  ]
theorem v0_171_pair : verseCount .Greek v0_171 = 119 ∧ verseTotal .Greek v0_171 = 15067 := ⟨rfl, rfl⟩

/-- John 5:8 (Pym 53, 5417). -/
def v0_172 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon],
    [.Alpha, .Rho, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Rho, .Alpha, .Beta, .Alpha, .Tau, .Tau, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota]
  ]
theorem v0_172_pair : verseCount .Greek v0_172 = 53 ∧ verseTotal .Greek v0_172 = 5417 := ⟨rfl, rfl⟩

/-- John 5:9 (Pym 93, 8403). -/
def v0_173 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Upsilon, .Gamma, .Iota, .Eta, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Rho, .Alpha, .Beta, .Alpha, .Tau, .Tau, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Pi, .Alpha, .Tau, .Epsilon, .Iota],
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha]
  ]
theorem v0_173_pair : verseCount .Greek v0_173 = 93 ∧ verseTotal .Greek v0_173 = 8403 := ⟨rfl, rfl⟩

/-- John 5:10 (Pym 79, 8236). -/
def v0_174 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Tau, .Omega],
    [.Tau, .Epsilon, .Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Mu, .Epsilon, .Nu, .Omega],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Alpha, .Rho, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Rho, .Alpha, .Beta, .Alpha, .Tau, .Tau, .Omicron, .Nu]
  ]
theorem v0_174_pair : verseCount .Greek v0_174 = 79 ∧ verseTotal .Greek v0_174 = 8236 := ⟨rfl, rfl⟩

/-- John 5:11 (Pym 78, 6005). -/
def v0_175 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Upsilon, .Gamma, .Iota, .Eta],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Rho, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Rho, .Alpha, .Beta, .Alpha, .Tau, .Tau, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota]
  ]
theorem v0_175_pair : verseCount .Greek v0_175 = 78 ∧ verseTotal .Greek v0_175 = 6005 := ⟨rfl, rfl⟩

/-- John 5:12 (Pym 58, 7401). -/
def v0_176 : VerseOf .Greek := [
    [.Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Iota, .Pi, .Omega, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Alpha, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota]
  ]
theorem v0_176_pair : verseCount .Greek v0_176 = 58 ∧ verseTotal .Greek v0_176 = 7401 := ⟨rfl, rfl⟩

/-- John 5:13 (Pym 61, 8013). -/
def v0_177 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Alpha, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Delta, .Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Nu, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon],
    [.Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Tau, .Omicron, .Pi, .Omega]
  ]
theorem v0_177_pair : verseCount .Greek v0_177 = 61 ∧ verseTotal .Greek v0_177 = 8013 := ⟨rfl, rfl⟩

/-- John 5:14 (Pym 101, 11393). -/
def v0_178 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Upsilon, .Rho, .Iota, .Sigma, .Kappa, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Iota, .Delta, .Epsilon],
    [.Upsilon, .Gamma, .Iota, .Eta, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Alpha, .SigmaFinal],
    [.Mu, .Eta, .Kappa, .Epsilon, .Tau, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Alpha, .Nu, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Tau, .Iota],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v0_178_pair : verseCount .Greek v0_178 = 101 ∧ verseTotal .Greek v0_178 = 11393 := ⟨rfl, rfl⟩

/-- John 5:15 (Pym 73, 6828). -/
def v0_179 : VerseOf .Greek := [
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Upsilon, .Gamma, .Iota, .Eta]
  ]
theorem v0_179_pair : verseCount .Greek v0_179 = 73 ∧ verseTotal .Greek v0_179 = 6828 := ⟨rfl, rfl⟩

/-- John 5:16 (Pym 60, 6881). -/
def v0_180 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Delta, .Iota, .Omega, .Kappa, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omega]
  ]
theorem v0_180_pair : verseCount .Greek v0_180 = 60 ∧ verseTotal .Greek v0_180 = 6881 := ⟨rfl, rfl⟩

/-- John 5:17 (Pym 57, 5675). -/
def v0_181 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Nu, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Iota],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Omicron, .Mu, .Alpha, .Iota]
  ]
theorem v0_181_pair : verseCount .Greek v0_181 = 57 ∧ verseTotal .Greek v0_181 = 5675 := ⟨rfl, rfl⟩

/-- John 5:18 (Pym 123, 12731). -/
def v0_182 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Omicron, .Upsilon, .Nu],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Upsilon, .Epsilon],
    [.Tau, .Omicron],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Iota, .Sigma, .Omicron, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Omega, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v0_182_pair : verseCount .Greek v0_182 = 123 ∧ verseTotal .Greek v0_182 = 12731 := ⟨rfl, rfl⟩

/-- John 5:19 (Pym 154, 15437). -/
def v0_183 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Nu, .Alpha, .Tau, .Omicron],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Nu],
    [.Alpha, .Phi],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Tau, .Iota],
    [.Beta, .Lambda, .Epsilon, .Pi, .Eta],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Alpha],
    [.Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Eta],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota]
  ]
theorem v0_183_pair : verseCount .Greek v0_183 = 154 ∧ verseTotal .Greek v0_183 = 15437 := ⟨rfl, rfl⟩

/-- John 5:20 (Pym 100, 11353). -/
def v0_184 : VerseOf .Greek := [
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Phi, .Iota, .Lambda, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Delta, .Epsilon, .Iota, .Kappa, .Nu, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omicron, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon, .Iota, .Xi, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Zeta, .Eta, .Tau, .Epsilon]
  ]
theorem v0_184_pair : verseCount .Greek v0_184 = 100 ∧ verseTotal .Greek v0_184 = 11353 := ⟨rfl, rfl⟩

/-- John 5:21 (Pym 72, 9216). -/
def v0_185 : VerseOf .Greek := [
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Zeta, .Omega, .Omicron, .Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Zeta, .Omega, .Omicron, .Pi, .Omicron, .Iota, .Epsilon, .Iota]
  ]
theorem v0_185_pair : verseCount .Greek v0_185 = 72 ∧ verseTotal .Greek v0_185 = 9216 := ⟨rfl, rfl⟩

/-- John 5:22 (Pym 55, 6207). -/
def v0_186 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Rho, .Iota, .Sigma, .Iota, .Nu],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Upsilon, .Iota, .Omega]
  ]
theorem v0_186_pair : verseCount .Greek v0_186 = 55 ∧ verseTotal .Greek v0_186 = 6207 := ⟨rfl, rfl⟩

/-- John 5:23 (Pym 88, 12718). -/
def v0_187 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Iota, .Mu, .Omega, .Sigma, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Tau, .Iota, .Mu, .Omega, .Sigma, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Omicron],
    [.Mu, .Eta],
    [.Tau, .Iota, .Mu, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Tau, .Iota, .Mu, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .Nu, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_187_pair : verseCount .Greek v0_187 = 88 ∧ verseTotal .Greek v0_187 = 12718 := ⟨rfl, rfl⟩

/-- John 5:24 (Pym 134, 16874). -/
def v0_188 : VerseOf .Greek := [
    [.Alpha, .Mu, .Eta, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Tau, .Omega],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .Nu, .Tau, .Iota],
    [.Mu, .Epsilon],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha, .Beta, .Epsilon, .Beta, .Eta, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Zeta, .Omega, .Eta, .Nu]
  ]
theorem v0_188_pair : verseCount .Greek v0_188 = 134 ∧ verseTotal .Greek v0_188 = 16874 := ⟨rfl, rfl⟩

/-- John 5:25 (Pym 106, 14338). -/
def v0_189 : VerseOf .Greek := [
    [.Alpha, .Mu, .Eta, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omega, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Tau, .Epsilon],
    [.Omicron, .Iota],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Zeta, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_189_pair : verseCount .Greek v0_189 = 106 ∧ verseTotal .Greek v0_189 = 14338 := ⟨rfl, rfl⟩

/-- John 5:26 (Pym 64, 12985). -/
def v0_190 : VerseOf .Greek := [
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Upsilon, .Iota, .Omega],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_190_pair : verseCount .Greek v0_190 = 64 ∧ verseTotal .Greek v0_190 = 12985 := ⟨rfl, rfl⟩

/-- John 5:27 (Pym 53, 6962). -/
def v0_191 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Rho, .Iota, .Sigma, .Iota, .Nu],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_191_pair : verseCount .Greek v0_191 = 53 ∧ verseTotal .Greek v0_191 = 6962 := ⟨rfl, rfl⟩

/-- John 5:28 (Pym 78, 10763). -/
def v0_192 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omega, .Rho, .Alpha],
    [.Epsilon, .Nu],
    [.Eta],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_192_pair : verseCount .Greek v0_192 = 78 ∧ verseTotal .Greek v0_192 = 10763 := ⟨rfl, rfl⟩

/-- John 5:29 (Pym 90, 9187). -/
def v0_193 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Tau, .Alpha],
    [.Alpha, .Gamma, .Alpha, .Theta, .Alpha],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .Nu],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Alpha],
    [.Phi, .Alpha, .Upsilon, .Lambda, .Alpha],
    [.Pi, .Rho, .Alpha, .Xi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .Nu],
    [.Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_193_pair : verseCount .Greek v0_193 = 90 ∧ verseTotal .Greek v0_193 = 9187 := ⟨rfl, rfl⟩

/-- John 5:30 (Pym 121, 14136). -/
def v0_194 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Nu],
    [.Alpha, .Pi],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omega],
    [.Kappa, .Rho, .Iota, .Nu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Kappa, .Rho, .Iota, .Sigma, .Iota, .SigmaFinal],
    [.Eta],
    [.Epsilon, .Mu, .Eta],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Zeta, .Eta, .Tau, .Omega],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Epsilon, .Mu, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon]
  ]
theorem v0_194_pair : verseCount .Greek v0_194 = 121 ∧ verseTotal .Greek v0_194 = 14136 := ⟨rfl, rfl⟩

/-- John 5:31 (Pym 50, 6797). -/
def v0_195 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omega],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Eta, .SigmaFinal]
  ]
theorem v0_195_pair : verseCount .Greek v0_195 = 50 ∧ verseTotal .Greek v0_195 = 6797 := ⟨rfl, rfl⟩

/-- John 5:32 (Pym 75, 7468). -/
def v0_196 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omega, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Lambda, .Eta, .Theta, .Eta, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha],
    [.Eta, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Epsilon, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Epsilon, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_196_pair : verseCount .Greek v0_196 = 75 ∧ verseTotal .Greek v0_196 = 7468 := ⟨rfl, rfl⟩

/-- John 5:33 (Pym 50, 4439). -/
def v0_197 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Alpha, .Lambda, .Kappa, .Alpha, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Kappa, .Epsilon],
    [.Tau, .Eta],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha]
  ]
theorem v0_197_pair : verseCount .Greek v0_197 = 50 ∧ verseTotal .Greek v0_197 = 4439 := ⟨rfl, rfl⟩

/-- John 5:34 (Pym 65, 9203). -/
def v0_198 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha, .Nu],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Omega],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Omega, .Theta, .Eta, .Tau, .Epsilon]
  ]
theorem v0_198_pair : verseCount .Greek v0_198 = 65 ∧ verseTotal .Greek v0_198 = 9203 := ⟨rfl, rfl⟩

/-- John 5:35 (Pym 84, 10537). -/
def v0_199 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Omicron],
    [.Lambda, .Upsilon, .Chi, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Alpha, .Iota, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Alpha, .Iota, .Nu, .Omega, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Eta, .Theta, .Epsilon, .Lambda, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Gamma, .Alpha, .Lambda, .Lambda, .Iota, .Alpha, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Omega, .Rho, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Phi, .Omega, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_199_pair : verseCount .Greek v0_199 = 84 ∧ verseTotal .Greek v0_199 = 10537 := ⟨rfl, rfl⟩

/-- John 5:36 (Pym 128, 17005). -/
def v0_200 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Epsilon, .Chi, .Omega],
    [.Tau, .Eta, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha, .Nu],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Alpha],
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omega, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Alpha],
    [.Pi, .Omicron, .Iota, .Omega],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Epsilon, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Mu, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Alpha, .Lambda, .Kappa, .Epsilon, .Nu]
  ]
theorem v0_200_pair : verseCount .Greek v0_200 = 128 ∧ verseTotal .Greek v0_200 = 17005 := ⟨rfl, rfl⟩

/-- John 5:37 (Pym 94, 12381). -/
def v0_201 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Kappa, .Epsilon, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Omega, .Pi, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Kappa, .Eta, .Kappa, .Omicron, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Alpha, .Tau, .Epsilon]
  ]
theorem v0_201_pair : verseCount .Greek v0_201 = 94 ∧ verseTotal .Greek v0_201 = 12381 := ⟨rfl, rfl⟩

/-- John 5:38 (Pym 80, 10167). -/
def v0_202 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Mu, .Epsilon, .Nu, .Omicron, .Nu, .Tau, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Nu],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon]
  ]
theorem v0_202_pair : verseCount .Greek v0_202 = 80 ∧ verseTotal .Greek v0_202 = 10167 := ⟨rfl, rfl⟩

/-- John 5:39 (Pym 92, 9860). -/
def v0_203 : VerseOf .Greek := [
    [.Epsilon, .Rho, .Alpha, .Upsilon, .Nu, .Alpha, .Tau, .Epsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Phi, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Alpha, .Iota],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Epsilon, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_203_pair : verseCount .Greek v0_203 = 92 ∧ verseTotal .Greek v0_203 = 9860 := ⟨rfl, rfl⟩

/-- John 5:40 (Pym 35, 3303). -/
def v0_204 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Epsilon, .Chi, .Eta, .Tau, .Epsilon]
  ]
theorem v0_204_pair : verseCount .Greek v0_204 = 35 ∧ verseTotal .Greek v0_204 = 3303 := ⟨rfl, rfl⟩

/-- John 5:41 (Pym 26, 3651). -/
def v0_205 : VerseOf .Greek := [
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Omicron, .Upsilon],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Omega]
  ]
theorem v0_205_pair : verseCount .Greek v0_205 = 26 ∧ verseTotal .Greek v0_205 = 3651 := ⟨rfl, rfl⟩

/-- John 5:42 (Pym 50, 6163). -/
def v0_206 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Gamma, .Nu, .Omega, .Kappa, .Alpha],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_206_pair : verseCount .Greek v0_206 = 50 ∧ verseTotal .Greek v0_206 = 6163 := ⟨rfl, rfl⟩

/-- John 5:43 (Pym 93, 11264). -/
def v0_207 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Epsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Lambda, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omega],
    [.Iota, .Delta, .Iota, .Omega],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Nu],
    [.Lambda, .Eta, .Mu, .Psi, .Epsilon, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_207_pair : verseCount .Greek v0_207 = 93 ∧ verseTotal .Greek v0_207 = 11264 := ⟨rfl, rfl⟩

/-- John 5:44 (Pym 89, 9777). -/
def v0_208 : VerseOf .Greek := [
    [.Pi, .Omega, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Pi, .Alpha, .Rho],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omega, .Nu],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota, .Tau, .Epsilon]
  ]
theorem v0_208_pair : verseCount .Greek v0_208 = 89 ∧ verseTotal .Greek v0_208 = 9777 := ⟨rfl, rfl⟩

/-- John 5:45 (Pym 85, 12176). -/
def v0_209 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Rho, .Eta, .Sigma, .Omega],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Rho, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Lambda, .Pi, .Iota, .Kappa, .Alpha, .Tau, .Epsilon]
  ]
theorem v0_209_pair : verseCount .Greek v0_209 = 85 ∧ verseTotal .Greek v0_209 = 12176 := ⟨rfl, rfl⟩

/-- John 5:46 (Pym 62, 6408). -/
def v0_210 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Rho, .Alpha, .Psi, .Epsilon, .Nu]
  ]
theorem v0_210_pair : verseCount .Greek v0_210 = 62 ∧ verseTotal .Greek v0_210 = 6408 := ⟨rfl, rfl⟩

/-- John 5:47 (Pym 64, 7283). -/
def v0_211 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Upsilon],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Pi, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Rho, .Eta, .Mu, .Alpha, .Sigma, .Iota, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Tau, .Epsilon]
  ]
theorem v0_211_pair : verseCount .Greek v0_211 = 64 ∧ verseTotal .Greek v0_211 = 7283 := ⟨rfl, rfl⟩

/-- John 6:1 (Pym 64, 5886). -/
def v0_212 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Tau, .Iota, .Beta, .Epsilon, .Rho, .Iota, .Alpha, .Delta, .Omicron, .SigmaFinal]
  ]
theorem v0_212_pair : verseCount .Greek v0_212 = 64 ∧ verseTotal .Greek v0_212 = 5886 := ⟨rfl, rfl⟩

/-- John 6:2 (Pym 68, 9627). -/
def v0_213 : VerseOf .Greek := [
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Theta, .Epsilon, .Omega, .Rho, .Omicron, .Upsilon, .Nu],
    [.Tau, .Alpha],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Alpha],
    [.Epsilon, .Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu]
  ]
theorem v0_213_pair : verseCount .Greek v0_213 = 68 ∧ verseTotal .Greek v0_213 = 9627 := ⟨rfl, rfl⟩

/-- John 6:3 (Pym 57, 6434). -/
def v0_214 : VerseOf .Greek := [
    [.Alpha, .Nu, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Eta, .Tau, .Omicron],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_214_pair : verseCount .Greek v0_214 = 57 ∧ verseTotal .Greek v0_214 = 6434 := ⟨rfl, rfl⟩

/-- John 6:4 (Pym 33, 4916). -/
def v0_215 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Sigma, .Chi, .Alpha],
    [.Eta],
    [.Epsilon, .Omicron, .Rho, .Tau, .Eta],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu]
  ]
theorem v0_215_pair : verseCount .Greek v0_215 = 33 ∧ verseTotal .Greek v0_215 = 4916 := ⟨rfl, rfl⟩

/-- John 6:5 (Pym 124, 15552). -/
def v0_216 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Alpha, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Omicron, .Lambda, .Upsilon, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .Nu],
    [.Pi, .Omicron, .Theta, .Epsilon, .Nu],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Phi, .Alpha, .Gamma, .Omega, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota]
  ]
theorem v0_216_pair : verseCount .Greek v0_216 = 124 ∧ verseTotal .Greek v0_216 = 15552 := ⟨rfl, rfl⟩

/-- John 6:6 (Pym 53, 4923). -/
def v0_217 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Zeta, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Eta, .Delta, .Epsilon, .Iota],
    [.Tau, .Iota],
    [.Epsilon, .Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Nu],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Nu]
  ]
theorem v0_217_pair : verseCount .Greek v0_217 = 53 ∧ verseTotal .Greek v0_217 = 4923 := ⟨rfl, rfl⟩

/-- John 6:7 (Pym 80, 10016). -/
def v0_218 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Sigma, .Iota, .Omega, .Nu],
    [.Delta, .Eta, .Nu, .Alpha, .Rho, .Iota, .Omega, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Rho, .Kappa, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Beta, .Rho, .Alpha, .Chi, .Upsilon],
    [.Tau, .Iota],
    [.Lambda, .Alpha, .Beta, .Eta]
  ]
theorem v0_218_pair : verseCount .Greek v0_218 = 80 ∧ verseTotal .Greek v0_218 = 10016 := ⟨rfl, rfl⟩

/-- John 6:8 (Pym 57, 8889). -/
def v0_219 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Upsilon]
  ]
theorem v0_219_pair : verseCount .Greek v0_219 = 57 ∧ verseTotal .Greek v0_219 = 8889 := ⟨rfl, rfl⟩

/-- John 6:9 (Pym 83, 10521). -/
def v0_220 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Alpha, .Iota, .Delta, .Alpha, .Rho, .Iota, .Omicron, .Nu],
    [.Omega, .Delta, .Epsilon],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Theta, .Iota, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Upsilon, .Omicron],
    [.Omicron, .Psi, .Alpha, .Rho, .Iota, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Sigma, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_220_pair : verseCount .Greek v0_220 = 83 ∧ verseTotal .Greek v0_220 = 10521 := ⟨rfl, rfl⟩

/-- John 6:10 (Pym 110, 13904). -/
def v0_221 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Pi, .Epsilon, .Sigma, .Epsilon, .Iota, .Nu],
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Chi, .Omicron, .Rho, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Tau, .Omicron, .Pi, .Omega],
    [.Alpha, .Nu, .Epsilon, .Pi, .Epsilon, .Sigma, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Iota, .Theta, .Mu, .Omicron, .Nu],
    [.Omega, .SigmaFinal],
    [.Pi, .Epsilon, .Nu, .Tau, .Alpha, .Kappa, .Iota, .Sigma, .Chi, .Iota, .Lambda, .Iota, .Omicron, .Iota]
  ]
theorem v0_221_pair : verseCount .Greek v0_221 = 110 ∧ verseTotal .Greek v0_221 = 13904 := ⟨rfl, rfl⟩

/-- John 6:11 (Pym 96, 12297). -/
def v0_222 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Psi, .Alpha, .Rho, .Iota, .Omega, .Nu],
    [.Omicron, .Sigma, .Omicron, .Nu],
    [.Eta, .Theta, .Epsilon, .Lambda, .Omicron, .Nu]
  ]
theorem v0_222_pair : verseCount .Greek v0_222 = 96 ∧ verseTotal .Greek v0_222 = 12297 := ⟨rfl, rfl⟩

/-- John 6:12 (Pym 86, 8361). -/
def v0_223 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu, .Epsilon, .Pi, .Lambda, .Eta, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Alpha, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Lambda, .Alpha, .Sigma, .Mu, .Alpha, .Tau, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Tau, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v0_223_pair : verseCount .Greek v0_223 = 86 ∧ verseTotal .Greek v0_223 = 8361 := ⟨rfl, rfl⟩

/-- John 6:13 (Pym 99, 13407). -/
def v0_224 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Mu, .Iota, .Sigma, .Alpha, .Nu],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Kappa, .Omicron, .Phi, .Iota, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Lambda, .Alpha, .Sigma, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Alpha, .Rho, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Rho, .Iota, .Theta, .Iota, .Nu, .Omega, .Nu],
    [.Alpha],
    [.Epsilon, .Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Beta, .Epsilon, .Beta, .Rho, .Omega, .Kappa, .Omicron, .Sigma, .Iota, .Nu]
  ]
theorem v0_224_pair : verseCount .Greek v0_224 = 99 ∧ verseTotal .Greek v0_224 = 13407 := ⟨rfl, rfl⟩

/-- John 6:14 (Pym 92, 10067). -/
def v0_225 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota],
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Omega, .SigmaFinal],
    [.Omicron],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu]
  ]
theorem v0_225_pair : verseCount .Greek v0_225 = 92 ∧ verseTotal .Greek v0_225 = 10067 := ⟨rfl, rfl⟩

/-- John 6:15 (Pym 103, 11536). -/
def v0_226 : VerseOf .Greek := [
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Gamma, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Pi, .Alpha, .Zeta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Alpha],
    [.Alpha, .Nu, .Epsilon, .Chi, .Omega, .Rho, .Eta, .Sigma, .Epsilon, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_226_pair : verseCount .Greek v0_226 = 103 ∧ verseTotal .Greek v0_226 = 11536 := ⟨rfl, rfl⟩

/-- John 6:16 (Pym 52, 5380). -/
def v0_227 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Psi, .Iota, .Alpha],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Beta, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu]
  ]
theorem v0_227_pair : verseCount .Greek v0_227 = 52 ∧ verseTotal .Greek v0_227 = 5380 := ⟨rfl, rfl⟩

/-- John 6:17 (Pym 108, 10608). -/
def v0_228 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Beta, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu],
    [.Eta, .Rho, .Chi, .Omicron, .Nu, .Tau, .Omicron],
    [.Pi, .Epsilon, .Rho, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Phi, .Alpha, .Rho, .Nu, .Alpha, .Omicron, .Upsilon, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Kappa, .Omicron, .Tau, .Iota, .Alpha],
    [.Eta, .Delta, .Eta],
    [.Epsilon, .Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Pi, .Omega],
    [.Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_228_pair : verseCount .Greek v0_228 = 108 ∧ verseTotal .Greek v0_228 = 10608 := ⟨rfl, rfl⟩

/-- John 6:18 (Pym 41, 3207). -/
def v0_229 : VerseOf .Greek := [
    [.Eta],
    [.Tau, .Epsilon],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha],
    [.Alpha, .Nu, .Epsilon, .Mu, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Tau, .Omicron]
  ]
theorem v0_229_pair : verseCount .Greek v0_229 = 41 ∧ verseTotal .Greek v0_229 = 3207 := ⟨rfl, rfl⟩

/-- John 6:19 (Pym 127, 13744). -/
def v0_230 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Eta, .Lambda, .Alpha, .Kappa, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Omega, .SigmaFinal],
    [.Sigma, .Tau, .Alpha, .Delta, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Kappa, .Omicron, .Sigma, .Iota],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Eta],
    [.Tau, .Rho, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Theta, .Epsilon, .Omega, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Upsilon],
    [.Gamma, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Phi, .Omicron, .Beta, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_230_pair : verseCount .Greek v0_230 = 127 ∧ verseTotal .Greek v0_230 = 13744 := ⟨rfl, rfl⟩

/-- John 6:20 (Pym 31, 2835). -/
def v0_231 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Mu, .Eta],
    [.Phi, .Omicron, .Beta, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_231_pair : verseCount .Greek v0_231 = 31 ∧ verseTotal .Greek v0_231 = 2835 := ⟨rfl, rfl⟩

/-- John 6:21 (Pym 75, 6772). -/
def v0_232 : VerseOf .Greek := [
    [.Eta, .Theta, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Upsilon, .Pi, .Eta, .Gamma, .Omicron, .Nu]
  ]
theorem v0_232_pair : verseCount .Greek v0_232 = 75 ∧ verseTotal .Greek v0_232 = 6772 := ⟨rfl, rfl⟩

/-- John 6:22 (Pym 160, 15028). -/
def v0_233 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Epsilon, .Pi, .Alpha, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Omicron],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Omega, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Lambda, .Omicron, .Iota, .Alpha, .Rho, .Iota, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Mu, .Omicron, .Nu, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Omicron, .Nu]
  ]
theorem v0_233_pair : verseCount .Greek v0_233 = 160 ∧ verseTotal .Greek v0_233 = 15028 := ⟨rfl, rfl⟩

/-- John 6:23 (Pym 84, 9899). -/
def v0_234 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Pi, .Lambda, .Omicron, .Iota, .Alpha, .Rho, .Iota, .Alpha],
    [.Epsilon, .Kappa],
    [.Tau, .Iota, .Beta, .Epsilon, .Rho, .Iota, .Alpha, .Delta, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Pi, .Omicron, .Upsilon],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Phi, .Alpha, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_234_pair : verseCount .Greek v0_234 = 84 ∧ verseTotal .Greek v0_234 = 9899 := ⟨rfl, rfl⟩

/-- John 6:24 (Pym 121, 12485). -/
def v0_235 : VerseOf .Greek := [
    [.Omicron, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Omicron],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Epsilon, .Beta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Pi, .Lambda, .Omicron, .Iota, .Alpha, .Rho, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Phi, .Alpha, .Rho, .Nu, .Alpha, .Omicron, .Upsilon, .Mu],
    [.Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu]
  ]
theorem v0_235_pair : verseCount .Greek v0_235 = 121 ∧ verseTotal .Greek v0_235 = 12485 := ⟨rfl, rfl⟩

/-- John 6:25 (Pym 60, 6802). -/
def v0_236 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Rho, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Rho, .Alpha, .Beta, .Beta, .Iota],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Omega, .Delta, .Epsilon],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Alpha, .SigmaFinal]
  ]
theorem v0_236_pair : verseCount .Greek v0_236 = 60 ∧ verseTotal .Greek v0_236 = 6802 := ⟨rfl, rfl⟩

/-- John 6:26 (Pym 109, 11927). -/
def v0_237 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Mu, .Epsilon],
    [.Omicron, .Upsilon, .Chi],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Tau, .Epsilon],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Phi, .Alpha, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Rho, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Chi, .Omicron, .Rho, .Tau, .Alpha, .Sigma, .Theta, .Eta, .Tau, .Epsilon]
  ]
theorem v0_237_pair : verseCount .Greek v0_237 = 109 ∧ verseTotal .Greek v0_237 = 11927 := ⟨rfl, rfl⟩

/-- John 6:27 (Pym 129, 15740). -/
def v0_238 : VerseOf .Greek := [
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Mu, .Eta],
    [.Tau, .Eta, .Nu],
    [.Beta, .Rho, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Lambda, .Upsilon, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Beta, .Rho, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Eta, .Nu],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Epsilon, .Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal]
  ]
theorem v0_238_pair : verseCount .Greek v0_238 = 129 ∧ verseTotal .Greek v0_238 = 15740 := ⟨rfl, rfl⟩

/-- John 6:28 (Pym 52, 6067). -/
def v0_239 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Omega, .Mu, .Epsilon, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Omega, .Mu, .Epsilon, .Theta, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_239_pair : verseCount .Greek v0_239 = 52 ∧ verseTotal .Greek v0_239 = 6067 := ⟨rfl, rfl⟩

/-- John 6:29 (Pym 87, 8660). -/
def v0_240 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Nu],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_240_pair : verseCount .Greek v0_240 = 87 ∧ verseTotal .Greek v0_240 = 8660 := ⟨rfl, rfl⟩

/-- John 6:30 (Pym 66, 8229). -/
def v0_241 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Iota, .Delta, .Omega, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Tau, .Iota],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Eta]
  ]
theorem v0_241_pair : verseCount .Greek v0_241 = 66 ∧ verseTotal .Greek v0_241 = 8229 := ⟨rfl, rfl⟩

/-- John 6:31 (Pym 91, 10929). -/
def v0_242 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Mu, .Alpha, .Nu, .Nu, .Alpha],
    [.Epsilon, .Phi, .Alpha, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Rho, .Eta, .Mu, .Omega],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu]
  ]
theorem v0_242_pair : verseCount .Greek v0_242 = 91 ∧ verseTotal .Greek v0_242 = 10929 := ⟨rfl, rfl⟩

/-- John 6:32 (Pym 130, 16661). -/
def v0_243 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Mu, .Omicron, .Upsilon],
    [.Delta, .Iota, .Delta, .Omega, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Iota, .Nu, .Omicron, .Nu]
  ]
theorem v0_243_pair : verseCount .Greek v0_243 = 130 ∧ verseTotal .Greek v0_243 = 16661 := ⟨rfl, rfl⟩

/-- John 6:33 (Pym 64, 9669). -/
def v0_244 : VerseOf .Greek := [
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Rho, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omega, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Delta, .Iota, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega]
  ]
theorem v0_244_pair : verseCount .Greek v0_244 = 64 ∧ verseTotal .Greek v0_244 = 9669 := ⟨rfl, rfl⟩

/-- John 6:34 (Pym 50, 5860). -/
def v0_245 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Delta, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_245_pair : verseCount .Greek v0_245 = 50 ∧ verseTotal .Greek v0_245 = 5860 := ⟨rfl, rfl⟩

/-- John 6:35 (Pym 101, 12809). -/
def v0_246 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Omicron],
    [.Alpha, .Rho, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Pi, .Epsilon, .Iota, .Nu, .Alpha, .Sigma, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Delta, .Iota, .Psi, .Eta, .Sigma, .Epsilon, .Iota],
    [.Pi, .Omega, .Pi, .Omicron, .Tau, .Epsilon]
  ]
theorem v0_246_pair : verseCount .Greek v0_246 = 101 ∧ verseTotal .Greek v0_246 = 12809 := ⟨rfl, rfl⟩

/-- John 6:36 (Pym 42, 4270). -/
def v0_247 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Alpha, .Tau, .Epsilon],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon]
  ]
theorem v0_247_pair : verseCount .Greek v0_247 = 42 ∧ verseTotal .Greek v0_247 = 4270 := ⟨rfl, rfl⟩

/-- John 6:37 (Pym 65, 6718). -/
def v0_248 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu],
    [.Omicron],
    [.Delta, .Iota, .Delta, .Omega, .Sigma, .Iota, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Eta, .Xi, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Omega],
    [.Epsilon, .Xi, .Omega]
  ]
theorem v0_248_pair : verseCount .Greek v0_248 = 65 ∧ verseTotal .Greek v0_248 = 6718 := ⟨rfl, rfl⟩

/-- John 6:38 (Pym 76, 8627). -/
def v0_249 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Epsilon, .Beta, .Eta, .Kappa, .Alpha],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Chi],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Omicron, .Iota, .Omega],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Epsilon, .Mu, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon]
  ]
theorem v0_249_pair : verseCount .Greek v0_249 = 76 ∧ verseTotal .Greek v0_249 = 8627 := ⟨rfl, rfl⟩

/-- John 6:39 (Pym 96, 12147). -/
def v0_250 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Alpha, .Nu],
    [.Omicron],
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Mu, .Eta],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Omega],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Tau, .Eta],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha]
  ]
theorem v0_250_pair : verseCount .Greek v0_250 = 96 ∧ verseTotal .Greek v0_250 = 12147 := ⟨rfl, rfl⟩

/-- John 6:40 (Pym 118, 17606). -/
def v0_251 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omega, .Rho, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Chi, .Eta],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Tau, .Eta],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha]
  ]
theorem v0_251_pair : verseCount .Greek v0_251 = 118 ∧ verseTotal .Greek v0_251 = 17606 := ⟨rfl, rfl⟩

/-- John 6:41 (Pym 72, 7777). -/
def v0_252 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omicron, .Gamma, .Gamma, .Upsilon, .Zeta, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Omicron],
    [.Alpha, .Rho, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon]
  ]
theorem v0_252_pair : verseCount .Greek v0_252 = 72 ∧ verseTotal .Greek v0_252 = 7777 := ⟨rfl, rfl⟩

/-- John 6:42 (Pym 109, 12947). -/
def v0_253 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Chi],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Iota, .Omega, .Sigma, .Eta, .Phi],
    [.Omicron, .Upsilon],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon, .Rho, .Alpha],
    [.Pi, .Omega, .SigmaFinal],
    [.Nu, .Upsilon, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Epsilon, .Beta, .Eta, .Kappa, .Alpha]
  ]
theorem v0_253_pair : verseCount .Greek v0_253 = 109 ∧ verseTotal .Greek v0_253 = 12947 := ⟨rfl, rfl⟩

/-- John 6:43 (Pym 49, 4421). -/
def v0_254 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Eta],
    [.Gamma, .Omicron, .Gamma, .Gamma, .Upsilon, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omega, .Nu]
  ]
theorem v0_254_pair : verseCount .Greek v0_254 = 49 ∧ verseTotal .Greek v0_254 = 4421 := ⟨rfl, rfl⟩

/-- John 6:44 (Pym 88, 10183). -/
def v0_255 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Omicron],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Epsilon, .Lambda, .Kappa, .Upsilon, .Sigma, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha]
  ]
theorem v0_255_pair : verseCount .Greek v0_255 = 88 ∧ verseTotal .Greek v0_255 = 10183 := ⟨rfl, rfl⟩

/-- John 6:45 (Pym 105, 10440). -/
def v0_256 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Alpha, .Kappa, .Tau, .Omicron, .Iota],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Theta, .Omega, .Nu],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon]
  ]
theorem v0_256_pair : verseCount .Greek v0_256 = 105 ∧ verseTotal .Greek v0_256 = 10440 := ⟨rfl, rfl⟩

/-- John 6:46 (Pym 64, 9195). -/
def v0_257 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Chi],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Epsilon, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Omicron],
    [.Omega, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha]
  ]
theorem v0_257_pair : verseCount .Greek v0_257 = 64 ∧ verseTotal .Greek v0_257 = 9195 := ⟨rfl, rfl⟩

/-- John 6:47 (Pym 40, 5927). -/
def v0_258 : VerseOf .Greek := [
    [.Alpha, .Mu, .Eta, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu]
  ]
theorem v0_258_pair : verseCount .Greek v0_258 = 40 ∧ verseTotal .Greek v0_258 = 5927 := ⟨rfl, rfl⟩

/-- John 6:48 (Pym 20, 3137). -/
def v0_259 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Omicron],
    [.Alpha, .Rho, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .SigmaFinal]
  ]
theorem v0_259_pair : verseCount .Greek v0_259 = 20 ∧ verseTotal .Greek v0_259 = 3137 := ⟨rfl, rfl⟩

/-- John 6:49 (Pym 46, 4815). -/
def v0_260 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Phi, .Alpha, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Rho, .Eta, .Mu, .Omega],
    [.Tau, .Omicron],
    [.Mu, .Alpha, .Nu, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Omicron, .Nu]
  ]
theorem v0_260_pair : verseCount .Greek v0_260 = 46 ∧ verseTotal .Greek v0_260 = 4815 := ⟨rfl, rfl⟩

/-- John 6:50 (Pym 68, 8154). -/
def v0_261 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Alpha, .Rho, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Phi, .Alpha, .Gamma, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Eta]
  ]
theorem v0_261_pair : verseCount .Greek v0_261 = 68 ∧ verseTotal .Greek v0_261 = 8154 := ⟨rfl, rfl⟩

/-- John 6:51 (Pym 132, 19668). -/
def v0_262 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Omicron],
    [.Alpha, .Rho, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Zeta, .Omega, .Nu],
    [.Omicron],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Phi, .Alpha, .Gamma, .Eta],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon],
    [.Zeta, .Eta, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Rho, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Omega, .Sigma, .Omega],
    [.Eta],
    [.Sigma, .Alpha, .Rho, .Xi],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Zeta, .Omega, .Eta, .SigmaFinal]
  ]
theorem v0_262_pair : verseCount .Greek v0_262 = 132 ∧ verseTotal .Greek v0_262 = 19668 := ⟨rfl, rfl⟩

/-- John 6:52 (Pym 85, 10142). -/
def v0_263 : VerseOf .Greek := [
    [.Epsilon, .Mu, .Alpha, .Chi, .Omicron, .Nu, .Tau, .Omicron],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Omega, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Iota, .Nu],
    [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu]
  ]
theorem v0_263_pair : verseCount .Greek v0_263 = 85 ∧ verseTotal .Greek v0_263 = 10142 := ⟨rfl, rfl⟩

/-- John 6:53 (Pym 114, 15014). -/
def v0_264 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Phi, .Alpha, .Gamma, .Eta, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Eta, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_264_pair : verseCount .Greek v0_264 = 114 ∧ verseTotal .Greek v0_264 = 15014 := ⟨rfl, rfl⟩

/-- John 6:54 (Pym 80, 12523). -/
def v0_265 : VerseOf .Greek := [
    [.Omicron],
    [.Tau, .Rho, .Omega, .Gamma, .Omega, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Nu, .Omega, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha]
  ]
theorem v0_265_pair : verseCount .Greek v0_265 = 80 ∧ verseTotal .Greek v0_265 = 12523 := ⟨rfl, rfl⟩

/-- John 6:55 (Pym 54, 5360). -/
def v0_266 : VerseOf .Greek := [
    [.Eta],
    [.Gamma, .Alpha, .Rho],
    [.Sigma, .Alpha, .Rho, .Xi],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Eta, .Theta, .Eta, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota],
    [.Beta, .Rho, .Omega, .Sigma, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Eta, .Theta, .Eta, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota],
    [.Pi, .Omicron, .Sigma, .Iota, .SigmaFinal]
  ]
theorem v0_266_pair : verseCount .Greek v0_266 = 54 ∧ verseTotal .Greek v0_266 = 5360 := ⟨rfl, rfl⟩

/-- John 6:56 (Pym 56, 7936). -/
def v0_267 : VerseOf .Greek := [
    [.Omicron],
    [.Tau, .Rho, .Omega, .Gamma, .Omega, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Nu, .Omega, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_267_pair : verseCount .Greek v0_267 = 56 ∧ verseTotal .Greek v0_267 = 7936 := ⟨rfl, rfl⟩

/-- John 6:57 (Pym 74, 8599). -/
def v0_268 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Mu, .Epsilon],
    [.Omicron],
    [.Zeta, .Omega, .Nu],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Zeta, .Omega],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Tau, .Rho, .Omega, .Gamma, .Omega, .Nu],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Zeta, .Eta, .Sigma, .Epsilon, .Iota],
    [.Delta, .Iota],
    [.Epsilon, .Mu, .Epsilon]
  ]
theorem v0_268_pair : verseCount .Greek v0_268 = 74 ∧ verseTotal .Greek v0_268 = 8599 := ⟨rfl, rfl⟩

/-- John 6:58 (Pym 103, 13275). -/
def v0_269 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Alpha, .Rho, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Xi],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Phi, .Alpha, .Gamma, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Omicron, .Nu],
    [.Omicron],
    [.Tau, .Rho, .Omega, .Gamma, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Zeta, .Eta, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha]
  ]
theorem v0_269_pair : verseCount .Greek v0_269 = 103 ∧ verseTotal .Greek v0_269 = 13275 := ⟨rfl, rfl⟩

/-- John 6:59 (Pym 40, 4999). -/
def v0_270 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Kappa, .Alpha, .Phi, .Alpha, .Rho, .Nu, .Alpha, .Omicron, .Upsilon, .Mu]
  ]
theorem v0_270_pair : verseCount .Greek v0_270 = 40 ∧ verseTotal .Greek v0_270 = 4999 := ⟨rfl, rfl⟩

/-- John 6:60 (Pym 86, 11436). -/
def v0_271 : VerseOf .Greek := [
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Sigma, .Kappa, .Lambda, .Eta, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota, .Nu]
  ]
theorem v0_271_pair : verseCount .Greek v0_271 = 86 ∧ verseTotal .Greek v0_271 = 11436 := ⟨rfl, rfl⟩

/-- John 6:61 (Pym 90, 11748). -/
def v0_272 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Delta, .Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Gamma, .Omicron, .Gamma, .Gamma, .Upsilon, .Zeta, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Zeta, .Epsilon, .Iota]
  ]
theorem v0_272_pair : verseCount .Greek v0_272 = 90 ∧ verseTotal .Greek v0_272 = 11748 := ⟨rfl, rfl⟩

/-- John 6:62 (Pym 58, 7392). -/
def v0_273 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Theta, .Epsilon, .Omega, .Rho, .Eta, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Nu, .Tau, .Alpha],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu]
  ]
theorem v0_273_pair : verseCount .Greek v0_273 = 58 ∧ verseTotal .Greek v0_273 = 7392 := ⟨rfl, rfl⟩

/-- John 6:63 (Pym 89, 10913). -/
def v0_274 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Zeta, .Omega, .Omicron, .Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu],
    [.Eta],
    [.Sigma, .Alpha, .Rho, .Xi],
    [.Omicron, .Upsilon, .Kappa],
    [.Omega, .Phi, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Tau, .Alpha],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Alpha],
    [.Epsilon, .Gamma, .Omega],
    [.Lambda, .Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Kappa, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Zeta, .Omega, .Eta],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_274_pair : verseCount .Greek v0_274 = 89 ∧ verseTotal .Greek v0_274 = 10913 := ⟨rfl, rfl⟩

/-- John 6:64 (Pym 107, 13216). -/
def v0_275 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Omicron, .Upsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Eta, .Delta, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Xi],
    [.Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omega, .Sigma, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_275_pair : verseCount .Greek v0_275 = 107 ∧ verseTotal .Greek v0_275 = 13216 := ⟨rfl, rfl⟩

/-- John 6:65 (Pym 85, 7824). -/
def v0_276 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Iota, .Rho, .Eta, .Kappa, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Eta],
    [.Delta, .Epsilon, .Delta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v0_276_pair : verseCount .Greek v0_276 = 85 ∧ verseTotal .Greek v0_276 = 7824 := ⟨rfl, rfl⟩

/-- John 6:66 (Pym 76, 10786). -/
def v0_277 : VerseOf .Greek := [
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Pi, .Alpha, .Tau, .Omicron, .Upsilon, .Nu]
  ]
theorem v0_277_pair : verseCount .Greek v0_277 = 76 ∧ verseTotal .Greek v0_277 = 10786 := ⟨rfl, rfl⟩

/-- John 6:67 (Pym 48, 4679). -/
def v0_278 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Tau, .Epsilon],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu]
  ]
theorem v0_278_pair : verseCount .Greek v0_278 = 48 ∧ verseTotal .Greek v0_278 = 4679 := ⟨rfl, rfl⟩

/-- John 6:68 (Pym 70, 9407). -/
def v0_279 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Chi, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_279_pair : verseCount .Greek v0_279 = 70 ∧ verseTotal .Greek v0_279 = 9407 := ⟨rfl, rfl⟩

/-- John 6:69 (Pym 53, 5098). -/
def v0_280 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Nu, .Omega, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Upsilon],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Alpha, .Gamma, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_280_pair : verseCount .Greek v0_280 = 53 ∧ verseTotal .Greek v0_280 = 5098 := ⟨rfl, rfl⟩

/-- John 6:70 (Pym 76, 8732). -/
def v0_281 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Epsilon, .Xi, .Alpha, .Mu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_281_pair : verseCount .Greek v0_281 = 76 ∧ verseTotal .Greek v0_281 = 8732 := ⟨rfl, rfl⟩

/-- John 6:71 (Pym 79, 9028). -/
def v0_282 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Nu],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Iota, .Sigma, .Kappa, .Alpha, .Rho, .Iota, .Omega, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Iota, .Delta, .Omicron, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha]
  ]
theorem v0_282_pair : verseCount .Greek v0_282 = 79 ∧ verseTotal .Greek v0_282 = 9028 := ⟨rfl, rfl⟩

/-- John 7:1 (Pym 108, 8806). -/
def v0_283 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Pi, .Alpha, .Tau, .Epsilon, .Iota],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Eta, .Theta, .Epsilon, .Lambda, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .Iota]
  ]
theorem v0_283_pair : verseCount .Greek v0_283 = 108 ∧ verseTotal .Greek v0_283 = 8806 := ⟨rfl, rfl⟩

/-- John 7:2 (Pym 37, 4122). -/
def v0_284 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .SigmaFinal],
    [.Eta],
    [.Epsilon, .Omicron, .Rho, .Tau, .Eta],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Eta],
    [.Sigma, .Kappa, .Eta, .Nu, .Omicron, .Pi, .Eta, .Gamma, .Iota, .Alpha]
  ]
theorem v0_284_pair : verseCount .Greek v0_284 = 37 ∧ verseTotal .Greek v0_284 = 4122 := ⟨rfl, rfl⟩

/-- John 7:3 (Pym 114, 11234). -/
def v0_285 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha, .Beta, .Eta, .Theta, .Iota],
    [.Epsilon, .Nu, .Tau, .Epsilon, .Upsilon, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omega, .Rho, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Alpha],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_285_pair : verseCount .Greek v0_285 = 114 ∧ verseTotal .Greek v0_285 = 11234 := ⟨rfl, rfl⟩

/-- John 7:4 (Pym 88, 11420). -/
def v0_286 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Iota],
    [.Epsilon, .Nu],
    [.Kappa, .Rho, .Upsilon, .Pi, .Tau, .Omega],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Sigma, .Omicron, .Nu],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega]
  ]
theorem v0_286_pair : verseCount .Greek v0_286 = 88 ∧ verseTotal .Greek v0_286 = 11420 := ⟨rfl, rfl⟩

/-- John 7:5 (Pym 38, 4610). -/
def v0_287 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_287_pair : verseCount .Greek v0_287 = 38 ∧ verseTotal .Greek v0_287 = 4610 := ⟨rfl, rfl⟩

/-- John 7:6 (Pym 82, 9200). -/
def v0_288 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Mu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Pi, .Omega],
    [.Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Upsilon, .Mu, .Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Omicron, .SigmaFinal]
  ]
theorem v0_288_pair : verseCount .Greek v0_288 = 82 ∧ verseTotal .Greek v0_288 = 9200 := ⟨rfl, rfl⟩

/-- John 7:7 (Pym 83, 10316). -/
def v0_289 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Mu, .Iota, .Sigma, .Epsilon, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Delta, .Epsilon],
    [.Mu, .Iota, .Sigma, .Epsilon, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omega],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_289_pair : verseCount .Greek v0_289 = 83 ∧ verseTotal .Greek v0_289 = 10316 := ⟨rfl, rfl⟩

/-- John 7:8 (Pym 84, 10436). -/
def v0_290 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Beta, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Omicron, .Rho, .Tau, .Eta, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Omicron, .Rho, .Tau, .Eta, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Epsilon, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Pi, .Omega],
    [.Pi, .Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Tau, .Alpha, .Iota]
  ]
theorem v0_290_pair : verseCount .Greek v0_290 = 84 ∧ verseTotal .Greek v0_290 = 10436 := ⟨rfl, rfl⟩

/-- John 7:9 (Pym 36, 3541). -/
def v0_291 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon, .Iota, .Nu, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha]
  ]
theorem v0_291_pair : verseCount .Greek v0_291 = 36 ∧ verseTotal .Greek v0_291 = 3541 := ⟨rfl, rfl⟩

/-- John 7:10 (Pym 78, 10989). -/
def v0_292 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Omicron, .Rho, .Tau, .Eta, .Nu],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta],
    [.Omicron, .Upsilon],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Rho, .Upsilon, .Pi, .Tau, .Omega]
  ]
theorem v0_292_pair : verseCount .Greek v0_292 = 78 ∧ verseTotal .Greek v0_292 = 10989 := ⟨rfl, rfl⟩

/-- John 7:11 (Pym 58, 5351). -/
def v0_293 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Epsilon, .Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Omicron, .Rho, .Tau, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Pi, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_293_pair : verseCount .Greek v0_293 = 58 ∧ verseTotal .Greek v0_293 = 5351 := ⟨rfl, rfl⟩

/-- John 7:12 (Pym 97, 8653). -/
def v0_294 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Omicron, .Gamma, .Gamma, .Upsilon, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Lambda, .Alpha, .Nu, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu]
  ]
theorem v0_294_pair : verseCount .Greek v0_294 = 97 ∧ verseTotal .Greek v0_294 = 8653 := ⟨rfl, rfl⟩

/-- John 7:13 (Pym 57, 6733). -/
def v0_295 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Nu, .Tau, .Omicron, .Iota],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Phi, .Omicron, .Beta, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu]
  ]
theorem v0_295_pair : verseCount .Greek v0_295 = 57 ∧ verseTotal .Greek v0_295 = 6733 := ⟨rfl, rfl⟩

/-- John 7:14 (Pym 55, 4447). -/
def v0_296 : VerseOf .Greek := [
    [.Eta, .Delta, .Eta],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Omicron, .Rho, .Tau, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Iota, .Epsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Nu]
  ]
theorem v0_296_pair : verseCount .Greek v0_296 = 55 ∧ verseTotal .Greek v0_296 = 4447 := ⟨rfl, rfl⟩

/-- John 7:15 (Pym 62, 6337). -/
def v0_297 : VerseOf .Greek := [
    [.Epsilon, .Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Zeta, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Alpha],
    [.Omicron, .Iota, .Delta, .Epsilon, .Nu],
    [.Mu, .Eta],
    [.Mu, .Epsilon, .Mu, .Alpha, .Theta, .Eta, .Kappa, .Omega, .SigmaFinal]
  ]
theorem v0_297_pair : verseCount .Greek v0_297 = 62 ∧ verseTotal .Greek v0_297 = 6337 := ⟨rfl, rfl⟩

/-- John 7:16 (Pym 71, 6992). -/
def v0_298 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Eta],
    [.Epsilon, .Mu, .Eta],
    [.Delta, .Iota, .Delta, .Alpha, .Chi, .Eta],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Mu, .Eta],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon]
  ]
theorem v0_298_pair : verseCount .Greek v0_298 = 71 ∧ verseTotal .Greek v0_298 = 6992 := ⟨rfl, rfl⟩

/-- John 7:17 (Pym 89, 10869). -/
def v0_299 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Lambda, .Eta],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Nu],
    [.Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Alpha, .Chi, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Epsilon, .Gamma, .Omega],
    [.Alpha, .Pi],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Lambda, .Omega]
  ]
theorem v0_299_pair : verseCount .Greek v0_299 = 89 ∧ verseTotal .Greek v0_299 = 10869 := ⟨rfl, rfl⟩

/-- John 7:18 (Pym 107, 13337). -/
def v0_300 : VerseOf .Greek := [
    [.Omicron],
    [.Alpha, .Phi],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Lambda, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Iota, .Delta, .Iota, .Alpha, .Nu],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Zeta, .Eta, .Tau, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Eta, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Delta, .Iota, .Kappa, .Iota, .Alpha],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_300_pair : verseCount .Greek v0_300 = 107 ∧ verseTotal .Greek v0_300 = 13337 := ⟨rfl, rfl⟩

/-- John 7:19 (Pym 76, 8693). -/
def v0_301 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Tau, .Iota],
    [.Mu, .Epsilon],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .Iota]
  ]
theorem v0_301_pair : verseCount .Greek v0_301 = 76 ∧ verseTotal .Greek v0_301 = 8693 := ⟨rfl, rfl⟩

/-- John 7:20 (Pym 48, 3990). -/
def v0_302 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Omicron],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omicron, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Sigma, .Epsilon],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .Iota]
  ]
theorem v0_302_pair : verseCount .Greek v0_302 = 48 ∧ verseTotal .Greek v0_302 = 3990 := ⟨rfl, rfl⟩

/-- John 7:21 (Pym 60, 4375). -/
def v0_303 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Zeta, .Epsilon, .Tau, .Epsilon]
  ]
theorem v0_303_pair : verseCount .Greek v0_303 = 60 ∧ verseTotal .Greek v0_303 = 4375 := ⟨rfl, rfl⟩

/-- John 7:22 (Pym 106, 16491). -/
def v0_304 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta, .Nu],
    [.Omicron, .Upsilon, .Chi],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omega],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Epsilon, .Mu, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu]
  ]
theorem v0_304_pair : verseCount .Greek v0_304 = 106 ∧ verseTotal .Greek v0_304 = 16491 := ⟨rfl, rfl⟩

/-- John 7:23 (Pym 103, 12036). -/
def v0_305 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta, .Nu],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Lambda, .Upsilon, .Theta, .Eta],
    [.Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Chi, .Omicron, .Lambda, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Upsilon, .Gamma, .Iota, .Eta],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha],
    [.Epsilon, .Nu],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omega]
  ]
theorem v0_305_pair : verseCount .Greek v0_305 = 103 ∧ verseTotal .Greek v0_305 = 12036 := ⟨rfl, rfl⟩

/-- John 7:24 (Pym 43, 3085). -/
def v0_306 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Tau],
    [.Omicron, .Psi, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Alpha, .Nu],
    [.Kappa, .Rho, .Iota, .Sigma, .Iota, .Nu],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Tau, .Epsilon]
  ]
theorem v0_306_pair : verseCount .Greek v0_306 = 43 ∧ verseTotal .Greek v0_306 = 3085 := ⟨rfl, rfl⟩

/-- John 7:25 (Pym 65, 8895). -/
def v0_307 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Iota, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Chi],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Nu],
    [.Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .Iota]
  ]
theorem v0_307_pair : verseCount .Greek v0_307 = 65 ∧ verseTotal .Greek v0_307 = 8895 := ⟨rfl, rfl⟩

/-- John 7:26 (Pym 89, 11056). -/
def v0_308 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Eta, .Pi, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Eta, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Gamma, .Nu, .Omega, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_308_pair : verseCount .Greek v0_308 = 89 ∧ verseTotal .Greek v0_308 = 11056 := ⟨rfl, rfl⟩

/-- John 7:27 (Pym 72, 7781). -/
def v0_309 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Pi, .Omicron, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Epsilon, .Rho, .Chi, .Eta, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Iota],
    [.Pi, .Omicron, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_309_pair : verseCount .Greek v0_309 = 72 ∧ verseTotal .Greek v0_309 = 7781 := ⟨rfl, rfl⟩

/-- John 7:28 (Pym 132, 13054). -/
def v0_310 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Rho, .Alpha, .Xi, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omega, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Kappa, .Alpha, .Mu, .Epsilon],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Pi, .Omicron, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Alpha],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Omicron, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon]
  ]
theorem v0_310_pair : verseCount .Greek v0_310 = 132 ∧ verseTotal .Greek v0_310 = 13054 := ⟨rfl, rfl⟩

/-- John 7:29 (Pym 47, 4618). -/
def v0_311 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu]
  ]
theorem v0_311_pair : verseCount .Greek v0_311 = 47 ∧ verseTotal .Greek v0_311 = 4618 := ⟨rfl, rfl⟩

/-- John 7:30 (Pym 77, 9668). -/
def v0_312 : VerseOf .Greek := [
    [.Epsilon, .Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Iota, .Alpha, .Sigma, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Eta, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Pi, .Omega],
    [.Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Eta],
    [.Omega, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_312_pair : verseCount .Greek v0_312 = 77 ∧ verseTotal .Greek v0_312 = 9668 := ⟨rfl, rfl⟩

/-- John 7:31 (Pym 98, 10027). -/
def v0_313 : VerseOf .Greek := [
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Epsilon, .Lambda, .Theta, .Eta],
    [.Mu, .Eta],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu, .Alpha],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Iota],
    [.Omega, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu]
  ]
theorem v0_313_pair : verseCount .Greek v0_313 = 98 ∧ verseTotal .Greek v0_313 = 10027 := ⟨rfl, rfl⟩

/-- John 7:32 (Pym 113, 13379). -/
def v0_314 : VerseOf .Greek := [
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon],
    [.Gamma, .Omicron, .Gamma, .Gamma, .Upsilon, .Zeta, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Upsilon, .Pi, .Eta, .Rho, .Epsilon, .Tau, .Alpha, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Iota, .Alpha, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_314_pair : verseCount .Greek v0_314 = 113 ∧ verseTotal .Greek v0_314 = 13379 := ⟨rfl, rfl⟩

/-- John 7:33 (Pym 66, 7989). -/
def v0_315 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Tau, .Iota],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Nu],
    [.Mu, .Epsilon, .Theta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Omega],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .Nu, .Tau, .Alpha],
    [.Mu, .Epsilon]
  ]
theorem v0_315_pair : verseCount .Greek v0_315 = 66 ∧ verseTotal .Greek v0_315 = 7989 := ⟨rfl, rfl⟩

/-- John 7:34 (Pym 58, 6429). -/
def v0_316 : VerseOf .Greek := [
    [.Zeta, .Eta, .Tau, .Eta, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Chi],
    [.Epsilon, .Upsilon, .Rho, .Eta, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu]
  ]
theorem v0_316_pair : verseCount .Greek v0_316 = 58 ∧ verseTotal .Greek v0_316 = 6429 := ⟨rfl, rfl⟩

/-- John 7:35 (Pym 144, 15107). -/
def v0_317 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Chi],
    [.Epsilon, .Upsilon, .Rho, .Eta, .Sigma, .Omicron, .Mu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Delta, .Iota, .Alpha, .Sigma, .Pi, .Omicron, .Rho, .Alpha, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Nu, .Omega, .Nu],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Nu, .Alpha, .SigmaFinal]
  ]
theorem v0_317_pair : verseCount .Greek v0_317 = 144 ∧ verseTotal .Greek v0_317 = 15107 := ⟨rfl, rfl⟩

/-- John 7:36 (Pym 83, 9207). -/
def v0_318 : VerseOf .Greek := [
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon],
    [.Zeta, .Eta, .Tau, .Eta, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Chi],
    [.Epsilon, .Upsilon, .Rho, .Eta, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu]
  ]
theorem v0_318_pair : verseCount .Greek v0_318 = 83 ∧ verseTotal .Greek v0_318 = 9207 := ⟨rfl, rfl⟩

/-- John 7:37 (Pym 96, 10673). -/
def v0_319 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Eta],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Tau, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Omicron, .Rho, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Iota],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Xi, .Epsilon, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Psi, .Alpha],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Sigma, .Theta, .Omega],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Nu, .Epsilon, .Tau, .Omega]
  ]
theorem v0_319_pair : verseCount .Greek v0_319 = 96 ∧ verseTotal .Greek v0_319 = 10673 := ⟨rfl, rfl⟩

/-- John 7:38 (Pym 76, 10433). -/
def v0_320 : VerseOf .Greek := [
    [.Omicron],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Eta],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Pi, .Omicron, .Tau, .Alpha, .Mu, .Omicron, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Omicron, .Iota, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Rho, .Epsilon, .Upsilon, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Zeta, .Omega, .Nu, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_320_pair : verseCount .Greek v0_320 = 76 ∧ verseTotal .Greek v0_320 = 10433 := ⟨rfl, rfl⟩

/-- John 7:39 (Pym 106, 12238). -/
def v0_321 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Epsilon, .Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Pi, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Eta, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Pi, .Omega],
    [.Epsilon, .Delta, .Omicron, .Xi, .Alpha, .Sigma, .Theta, .Eta]
  ]
theorem v0_321_pair : verseCount .Greek v0_321 = 106 ∧ verseTotal .Greek v0_321 = 12238 := ⟨rfl, rfl⟩

/-- John 7:40 (Pym 68, 11907). -/
def v0_322 : VerseOf .Greek := [
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Omega, .SigmaFinal],
    [.Omicron],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_322_pair : verseCount .Greek v0_322 = 68 ∧ verseTotal .Greek v0_322 = 11907 := ⟨rfl, rfl⟩

/-- John 7:41 (Pym 73, 7253). -/
def v0_323 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_323_pair : verseCount .Greek v0_323 = 73 ∧ verseTotal .Greek v0_323 = 7253 := ⟨rfl, rfl⟩

/-- John 7:42 (Pym 83, 9955). -/
def v0_324 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Chi],
    [.Eta],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Beta, .Eta, .Theta, .Lambda, .Epsilon, .Epsilon, .Mu],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Omega, .Mu, .Eta, .SigmaFinal],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_324_pair : verseCount .Greek v0_324 = 83 ∧ verseTotal .Greek v0_324 = 9955 := ⟨rfl, rfl⟩

/-- John 7:43 (Pym 31, 5499). -/
def v0_325 : VerseOf .Greek := [
    [.Sigma, .Chi, .Iota, .Sigma, .Mu, .Alpha],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Chi, .Lambda, .Omega],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_325_pair : verseCount .Greek v0_325 = 31 ∧ verseTotal .Greek v0_325 = 5499 := ⟨rfl, rfl⟩

/-- John 7:44 (Pym 64, 6736). -/
def v0_326 : VerseOf .Greek := [
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Eta, .Theta, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Iota, .Alpha, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal]
  ]
theorem v0_326_pair : verseCount .Greek v0_326 = 64 ∧ verseTotal .Greek v0_326 = 6736 := ⟨rfl, rfl⟩

/-- John 7:45 (Pym 89, 9003). -/
def v0_327 : VerseOf .Greek := [
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Iota],
    [.Upsilon, .Pi, .Eta, .Rho, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Gamma, .Alpha, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_327_pair : verseCount .Greek v0_327 = 89 ∧ verseTotal .Greek v0_327 = 9003 := ⟨rfl, rfl⟩

/-- John 7:46 (Pym 50, 5811). -/
def v0_328 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Upsilon, .Pi, .Eta, .Rho, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Pi, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal]
  ]
theorem v0_328_pair : verseCount .Greek v0_328 = 50 ∧ verseTotal .Greek v0_328 = 5811 := ⟨rfl, rfl⟩

/-- John 7:47 (Pym 51, 4169). -/
def v0_329 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Pi, .Lambda, .Alpha, .Nu, .Eta, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_329_pair : verseCount .Greek v0_329 = 51 ∧ verseTotal .Greek v0_329 = 4169 := ⟨rfl, rfl⟩

/-- John 7:48 (Pym 51, 8850). -/
def v0_330 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Eta],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omega, .Nu]
  ]
theorem v0_330_pair : verseCount .Greek v0_330 = 51 ∧ verseTotal .Greek v0_330 = 8850 := ⟨rfl, rfl⟩

/-- John 7:49 (Pym 47, 5735). -/
def v0_331 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Omicron],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Mu, .Eta],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Epsilon, .Pi, .Alpha, .Rho, .Alpha, .Tau, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v0_331_pair : verseCount .Greek v0_331 = 47 ∧ verseTotal .Greek v0_331 = 5735 := ⟨rfl, rfl⟩

/-- John 7:50 (Pym 59, 8037). -/
def v0_332 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Nu, .Iota, .Kappa, .Omicron, .Delta, .Eta, .Mu, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omega, .Nu],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_332_pair : verseCount .Greek v0_332 = 59 ∧ verseTotal .Greek v0_332 = 8037 := ⟨rfl, rfl⟩

/-- John 7:51 (Pym 67, 8145). -/
def v0_333 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Eta],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Nu, .Omega],
    [.Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota]
  ]
theorem v0_333_pair : verseCount .Greek v0_333 = 67 ∧ verseTotal .Greek v0_333 = 8145 := ⟨rfl, rfl⟩

/-- John 7:52 (Pym 98, 8003). -/
def v0_334 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Epsilon, .Rho, .Alpha, .Upsilon, .Nu, .Eta, .Sigma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_334_pair : verseCount .Greek v0_334 = 98 ∧ verseTotal .Greek v0_334 = 8003 := ⟨rfl, rfl⟩

/-- John 8:12 (Pym 112, 15613). -/
def v0_335 : VerseOf .Greek := [
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Tau, .Omicron],
    [.Phi, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Omicron],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Omega, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Eta, .Sigma, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Kappa, .Omicron, .Tau, .Iota, .Alpha],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Xi, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Phi, .Omega, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .SigmaFinal]
  ]
theorem v0_335_pair : verseCount .Greek v0_335 = 112 ∧ verseTotal .Greek v0_335 = 15613 := ⟨rfl, rfl⟩

/-- John 8:13 (Pym 71, 9486). -/
def v0_336 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Sigma, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Eta],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Eta, .SigmaFinal]
  ]
theorem v0_336_pair : verseCount .Greek v0_336 = 71 ∧ verseTotal .Greek v0_336 = 9486 := ⟨rfl, rfl⟩

/-- John 8:14 (Pym 140, 15742). -/
def v0_337 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omega],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Eta, .Theta, .Eta, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Pi, .Omicron, .Theta, .Epsilon, .Nu],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Omega],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Pi, .Omicron, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Alpha, .Iota],
    [.Eta],
    [.Pi, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Omega]
  ]
theorem v0_337_pair : verseCount .Greek v0_337 = 140 ∧ verseTotal .Greek v0_337 = 15742 := ⟨rfl, rfl⟩

/-- John 8:15 (Pym 40, 4935). -/
def v0_338 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Omicron, .Upsilon],
    [.Kappa, .Rho, .Iota, .Nu, .Omega],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Alpha]
  ]
theorem v0_338_pair : verseCount .Greek v0_338 = 40 ∧ verseTotal .Greek v0_338 = 4935 := ⟨rfl, rfl⟩

/-- John 8:16 (Pym 77, 7069). -/
def v0_339 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Kappa, .Rho, .Iota, .Nu, .Omega],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Eta],
    [.Kappa, .Rho, .Iota, .Sigma, .Iota, .SigmaFinal],
    [.Eta],
    [.Epsilon, .Mu, .Eta],
    [.Alpha, .Lambda, .Eta, .Theta, .Iota, .Nu, .Eta],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Gamma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Pi, .Alpha, .Tau, .Eta, .Rho]
  ]
theorem v0_339_pair : verseCount .Greek v0_339 = 77 ∧ verseTotal .Greek v0_339 = 7069 := ⟨rfl, rfl⟩

/-- John 8:17 (Pym 65, 9933). -/
def v0_340 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Nu, .Omicron, .Mu, .Omega],
    [.Delta, .Epsilon],
    [.Tau, .Omega],
    [.Upsilon, .Mu, .Epsilon, .Tau, .Epsilon, .Rho, .Omega],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Delta, .Upsilon, .Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Eta],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha],
    [.Alpha, .Lambda, .Eta, .Theta, .Eta, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_340_pair : verseCount .Greek v0_340 = 65 ∧ verseTotal .Greek v0_340 = 9933 := ⟨rfl, rfl⟩

/-- John 8:18 (Pym 60, 7472). -/
def v0_341 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Omicron],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omega, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Epsilon, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Omicron],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Pi, .Alpha, .Tau, .Eta, .Rho]
  ]
theorem v0_341_pair : verseCount .Greek v0_341 = 60 ∧ verseTotal .Greek v0_341 = 7472 := ⟨rfl, rfl⟩

/-- John 8:19 (Pym 107, 11284). -/
def v0_342 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Sigma, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Epsilon, .Mu, .Epsilon],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota],
    [.Epsilon, .Mu, .Epsilon],
    [.Eta, .Delta, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Nu],
    [.Eta, .Delta, .Epsilon, .Iota, .Tau, .Epsilon]
  ]
theorem v0_342_pair : verseCount .Greek v0_342 = 107 ∧ verseTotal .Greek v0_342 = 11284 := ⟨rfl, rfl⟩

/-- John 8:20 (Pym 97, 14437). -/
def v0_343 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Gamma, .Alpha, .Zeta, .Omicron, .Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Iota, .Omega],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Pi, .Omega],
    [.Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Eta],
    [.Omega, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_343_pair : verseCount .Greek v0_343 = 97 ∧ verseTotal .Greek v0_343 = 14437 := ⟨rfl, rfl⟩

/-- John 8:21 (Pym 101, 12015). -/
def v0_344 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Zeta, .Eta, .Tau, .Eta, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Omega],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu]
  ]
theorem v0_344_pair : verseCount .Greek v0_344 = 101 ∧ verseTotal .Greek v0_344 = 12015 := ⟨rfl, rfl⟩

/-- John 8:22 (Pym 78, 8111). -/
def v0_345 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Mu, .Eta, .Tau, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Omega],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu]
  ]
theorem v0_345_pair : verseCount .Greek v0_345 = 78 ∧ verseTotal .Greek v0_345 = 8111 := ⟨rfl, rfl⟩

/-- John 8:23 (Pym 101, 16268). -/
def v0_346 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Omega],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_346_pair : verseCount .Greek v0_346 = 101 ∧ verseTotal .Greek v0_346 = 16268 := ⟨rfl, rfl⟩

/-- John 8:24 (Pym 103, 10502). -/
def v0_347 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Eta, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_347_pair : verseCount .Greek v0_347 = 103 ∧ verseTotal .Greek v0_347 = 10502 := ⟨rfl, rfl⟩

/-- John 8:25 (Pym 60, 8287). -/
def v0_348 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Sigma, .Upsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Rho, .Chi, .Eta, .Nu],
    [.Omicron],
    [.Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Lambda, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_348_pair : verseCount .Greek v0_348 = 60 ∧ verseTotal .Greek v0_348 = 8287 := ⟨rfl, rfl⟩

/-- John 8:26 (Pym 95, 11350). -/
def v0_349 : VerseOf .Greek := [
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Chi, .Omega],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Alpha, .Lambda, .Eta, .Theta, .Eta, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Alpha],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Pi, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Lambda, .Alpha, .Lambda, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu]
  ]
theorem v0_349_pair : verseCount .Greek v0_349 = 95 ∧ verseTotal .Greek v0_349 = 11350 := ⟨rfl, rfl⟩

/-- John 8:27 (Pym 34, 3965). -/
def v0_350 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Nu, .Omega, .Sigma, .Alpha, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu]
  ]
theorem v0_350_pair : verseCount .Greek v0_350 = 34 ∧ verseTotal .Greek v0_350 = 3965 := ⟨rfl, rfl⟩

/-- John 8:28 (Pym 121, 17407). -/
def v0_351 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Upsilon, .Psi, .Omega, .Sigma, .Eta, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Omega],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Delta, .Iota, .Delta, .Alpha, .Xi, .Epsilon, .Nu],
    [.Mu, .Epsilon],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Lambda, .Alpha, .Lambda, .Omega]
  ]
theorem v0_351_pair : verseCount .Greek v0_351 = 121 ∧ verseTotal .Greek v0_351 = 17407 := ⟨rfl, rfl⟩

/-- John 8:29 (Pym 69, 9359). -/
def v0_352 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Phi, .Eta, .Kappa, .Epsilon, .Nu],
    [.Mu, .Epsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Tau, .Alpha],
    [.Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Omicron, .Iota, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon]
  ]
theorem v0_352_pair : verseCount .Greek v0_352 = 69 ∧ verseTotal .Greek v0_352 = 9359 := ⟨rfl, rfl⟩

/-- John 8:30 (Pym 43, 5901). -/
def v0_353 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_353_pair : verseCount .Greek v0_353 = 43 ∧ verseTotal .Greek v0_353 = 5901 := ⟨rfl, rfl⟩

/-- John 8:31 (Pym 98, 14902). -/
def v0_354 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Kappa, .Omicron, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Iota, .Nu, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Tau, .Omega],
    [.Epsilon, .Mu, .Omega],
    [.Alpha, .Lambda, .Eta, .Theta, .Omega, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Epsilon]
  ]
theorem v0_354_pair : verseCount .Greek v0_354 = 98 ∧ verseTotal .Greek v0_354 = 14902 := ⟨rfl, rfl⟩

/-- John 8:32 (Pym 48, 4088). -/
def v0_355 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Omega, .Sigma, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_355_pair : verseCount .Greek v0_355 = 48 ∧ verseTotal .Greek v0_355 = 4088 := ⟨rfl, rfl⟩

/-- John 8:33 (Pym 97, 8997). -/
def v0_356 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Iota],
    [.Delta, .Epsilon, .Delta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Pi, .Omega, .Pi, .Omicron, .Tau, .Epsilon],
    [.Pi, .Omega, .SigmaFinal],
    [.Sigma, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Omicron, .Iota],
    [.Gamma, .Epsilon, .Nu, .Eta, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_356_pair : verseCount .Greek v0_356 = 97 ∧ verseTotal .Greek v0_356 = 8997 := ⟨rfl, rfl⟩

/-- John 8:34 (Pym 82, 8810). -/
def v0_357 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Pi, .Omicron, .Iota, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_357_pair : verseCount .Greek v0_357 = 82 ∧ verseTotal .Greek v0_357 = 8810 := ⟨rfl, rfl⟩

/-- John 8:35 (Pym 57, 5761). -/
def v0_358 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha]
  ]
theorem v0_358_pair : verseCount .Greek v0_358 = 57 ∧ verseTotal .Greek v0_358 = 5761 := ⟨rfl, rfl⟩

/-- John 8:36 (Pym 45, 6007). -/
def v0_359 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Omega, .Sigma, .Eta],
    [.Omicron, .Nu, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_359_pair : verseCount .Greek v0_359 = 45 ∧ verseTotal .Greek v0_359 = 6007 := ⟨rfl, rfl⟩

/-- John 8:37 (Pym 73, 6583). -/
def v0_360 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Mu, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Mu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Chi, .Omega, .Rho, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_360_pair : verseCount .Greek v0_360 = 73 ∧ verseTotal .Greek v0_360 = 6583 := ⟨rfl, rfl⟩

/-- John 8:38 (Pym 65, 8764). -/
def v0_361 : VerseOf .Greek := [
    [.Alpha],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Tau, .Rho, .Iota],
    [.Lambda, .Alpha, .Lambda, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon]
  ]
theorem v0_361_pair : verseCount .Greek v0_361 = 65 ∧ verseTotal .Greek v0_361 = 8764 := ⟨rfl, rfl⟩

/-- John 8:39 (Pym 105, 9947). -/
def v0_362 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Eta, .Mu, .Omega, .Nu],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon]
  ]
theorem v0_362_pair : verseCount .Greek v0_362 = 105 ∧ verseTotal .Greek v0_362 = 9947 := ⟨rfl, rfl⟩

/-- John 8:40 (Pym 98, 8659). -/
def v0_363 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu],
    [.Delta, .Epsilon],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Mu, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Lambda, .Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Kappa, .Alpha],
    [.Eta, .Nu],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu]
  ]
theorem v0_363_pair : verseCount .Greek v0_363 = 98 ∧ verseTotal .Greek v0_363 = 8659 := ⟨rfl, rfl⟩

/-- John 8:41 (Pym 90, 9323). -/
def v0_364 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Pi, .Omicron, .Rho, .Nu, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Mu, .Epsilon, .Theta, .Alpha],
    [.Epsilon, .Nu, .Alpha],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu]
  ]
theorem v0_364_pair : verseCount .Greek v0_364 = 90 ∧ verseTotal .Greek v0_364 = 9323 := ⟨rfl, rfl⟩

/-- John 8:42 (Pym 121, 11591). -/
def v0_365 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Eta, .Nu],
    [.Eta, .Gamma, .Alpha, .Pi, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Nu],
    [.Epsilon, .Mu, .Epsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omega],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Pi],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Alpha],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu]
  ]
theorem v0_365_pair : verseCount .Greek v0_365 = 121 ∧ verseTotal .Greek v0_365 = 11591 := ⟨rfl, rfl⟩

/-- John 8:43 (Pym 66, 6432). -/
def v0_366 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Iota],
    [.Tau, .Eta, .Nu],
    [.Lambda, .Alpha, .Lambda, .Iota, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Mu, .Eta, .Nu],
    [.Omicron, .Upsilon],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Mu, .Omicron, .Nu]
  ]
theorem v0_366_pair : verseCount .Greek v0_366 = 66 ∧ verseTotal .Greek v0_366 = 6432 := ⟨rfl, rfl⟩

/-- John 8:44 (Pym 208, 25447) — word-decomposed (long verse). -/
def v0_367_w0 : WordOf .Greek := [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal]
def v0_367_w1 : WordOf .Greek := [.Epsilon, .Kappa]
def v0_367_w2 : WordOf .Greek := [.Tau, .Omicron, .Upsilon]
def v0_367_w3 : WordOf .Greek := [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal]
def v0_367_w4 : WordOf .Greek := [.Tau, .Omicron, .Upsilon]
def v0_367_w5 : WordOf .Greek := [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .Upsilon]
def v0_367_w6 : WordOf .Greek := [.Epsilon, .Sigma, .Tau, .Epsilon]
def v0_367_w7 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_367_w8 : WordOf .Greek := [.Tau, .Alpha, .SigmaFinal]
def v0_367_w9 : WordOf .Greek := [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .SigmaFinal]
def v0_367_w10 : WordOf .Greek := [.Tau, .Omicron, .Upsilon]
def v0_367_w11 : WordOf .Greek := [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal]
def v0_367_w12 : WordOf .Greek := [.Upsilon, .Mu, .Omega, .Nu]
def v0_367_w13 : WordOf .Greek := [.Theta, .Epsilon, .Lambda, .Epsilon, .Tau, .Epsilon]
def v0_367_w14 : WordOf .Greek := [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Nu]
def v0_367_w15 : WordOf .Greek := [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal]
def v0_367_w16 : WordOf .Greek := [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Kappa, .Tau, .Omicron, .Nu, .Omicron, .SigmaFinal]
def v0_367_w17 : WordOf .Greek := [.Eta, .Nu]
def v0_367_w18 : WordOf .Greek := [.Alpha, .Pi]
def v0_367_w19 : WordOf .Greek := [.Alpha, .Rho, .Chi, .Eta, .SigmaFinal]
def v0_367_w20 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_367_w21 : WordOf .Greek := [.Epsilon, .Nu]
def v0_367_w22 : WordOf .Greek := [.Tau, .Eta]
def v0_367_w23 : WordOf .Greek := [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha]
def v0_367_w24 : WordOf .Greek := [.Omicron, .Upsilon, .Kappa]
def v0_367_w25 : WordOf .Greek := [.Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Nu]
def v0_367_w26 : WordOf .Greek := [.Omicron, .Tau, .Iota]
def v0_367_w27 : WordOf .Greek := [.Omicron, .Upsilon, .Kappa]
def v0_367_w28 : WordOf .Greek := [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
def v0_367_w29 : WordOf .Greek := [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha]
def v0_367_w30 : WordOf .Greek := [.Epsilon, .Nu]
def v0_367_w31 : WordOf .Greek := [.Alpha, .Upsilon, .Tau, .Omega]
def v0_367_w32 : WordOf .Greek := [.Omicron, .Tau, .Alpha, .Nu]
def v0_367_w33 : WordOf .Greek := [.Lambda, .Alpha, .Lambda, .Eta]
def v0_367_w34 : WordOf .Greek := [.Tau, .Omicron]
def v0_367_w35 : WordOf .Greek := [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .SigmaFinal]
def v0_367_w36 : WordOf .Greek := [.Epsilon, .Kappa]
def v0_367_w37 : WordOf .Greek := [.Tau, .Omega, .Nu]
def v0_367_w38 : WordOf .Greek := [.Iota, .Delta, .Iota, .Omega, .Nu]
def v0_367_w39 : WordOf .Greek := [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota]
def v0_367_w40 : WordOf .Greek := [.Omicron, .Tau, .Iota]
def v0_367_w41 : WordOf .Greek := [.Psi, .Epsilon, .Upsilon, .Sigma, .Tau, .Eta, .SigmaFinal]
def v0_367_w42 : WordOf .Greek := [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
def v0_367_w43 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_367_w44 : WordOf .Greek := [.Omicron]
def v0_367_w45 : WordOf .Greek := [.Pi, .Alpha, .Tau, .Eta, .Rho]
def v0_367_w46 : WordOf .Greek := [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
def v0_367 : VerseOf .Greek := [v0_367_w0, v0_367_w1, v0_367_w2, v0_367_w3, v0_367_w4, v0_367_w5, v0_367_w6, v0_367_w7, v0_367_w8, v0_367_w9, v0_367_w10, v0_367_w11, v0_367_w12, v0_367_w13, v0_367_w14, v0_367_w15, v0_367_w16, v0_367_w17, v0_367_w18, v0_367_w19, v0_367_w20, v0_367_w21, v0_367_w22, v0_367_w23, v0_367_w24, v0_367_w25, v0_367_w26, v0_367_w27, v0_367_w28, v0_367_w29, v0_367_w30, v0_367_w31, v0_367_w32, v0_367_w33, v0_367_w34, v0_367_w35, v0_367_w36, v0_367_w37, v0_367_w38, v0_367_w39, v0_367_w40, v0_367_w41, v0_367_w42, v0_367_w43, v0_367_w44, v0_367_w45, v0_367_w46]
theorem v0_367_pair : verseCount .Greek v0_367 = 208 ∧ verseTotal .Greek v0_367 = 25447 := ⟨rfl, rfl⟩

/-- John 8:45 (Pym 37, 4402). -/
def v0_368 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Omicron, .Upsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Omicron, .Iota]
  ]
theorem v0_368_pair : verseCount .Greek v0_368 = 37 ∧ verseTotal .Greek v0_368 = 4402 := ⟨rfl, rfl⟩

/-- John 8:46 (Pym 68, 7258). -/
def v0_369 : VerseOf .Greek := [
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Chi, .Epsilon, .Iota],
    [.Mu, .Epsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Omicron, .Iota]
  ]
theorem v0_369_pair : verseCount .Greek v0_369 = 68 ∧ verseTotal .Greek v0_369 = 7258 := ⟨rfl, rfl⟩

/-- John 8:47 (Pym 75, 10470). -/
def v0_370 : VerseOf .Greek := [
    [.Omicron],
    [.Omega, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Epsilon]
  ]
theorem v0_370_pair : verseCount .Greek v0_370 = 75 ∧ verseTotal .Greek v0_370 = 10470 := ⟨rfl, rfl⟩

/-- John 8:48 (Pym 85, 7815). -/
def v0_371 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Alpha, .Mu, .Alpha, .Rho, .Iota, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Sigma, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omicron, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_371_pair : verseCount .Greek v0_371 = 85 ∧ verseTotal .Greek v0_371 = 7815 := ⟨rfl, rfl⟩

/-- John 8:49 (Pym 71, 8158). -/
def v0_372 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omega],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Iota, .Mu, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Tau, .Iota, .Mu, .Alpha, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Epsilon]
  ]
theorem v0_372_pair : verseCount .Greek v0_372 = 71 ∧ verseTotal .Greek v0_372 = 8158 := ⟨rfl, rfl⟩

/-- John 8:50 (Pym 42, 6316). -/
def v0_373 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon],
    [.Zeta, .Eta, .Tau, .Omega],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Zeta, .Eta, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Rho, .Iota, .Nu, .Omega, .Nu]
  ]
theorem v0_373_pair : verseCount .Greek v0_373 = 42 ∧ verseTotal .Greek v0_373 = 6316 := ⟨rfl, rfl⟩

/-- John 8:51 (Pym 69, 7160). -/
def v0_374 : VerseOf .Greek := [
    [.Alpha, .Mu, .Eta, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Mu, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Eta, .Rho, .Eta, .Sigma, .Eta],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Theta, .Epsilon, .Omega, .Rho, .Eta, .Sigma, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha]
  ]
theorem v0_374_pair : verseCount .Greek v0_374 = 69 ∧ verseTotal .Greek v0_374 = 7160 := ⟨rfl, rfl⟩

/-- John 8:52 (Pym 139, 13876). -/
def v0_375 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Epsilon, .Gamma, .Nu, .Omega, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omicron, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .Rho, .Eta, .Sigma, .Eta],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Gamma, .Epsilon, .Upsilon, .Sigma, .Eta, .Tau, .Alpha, .Iota],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha]
  ]
theorem v0_375_pair : verseCount .Greek v0_375 = 139 ∧ verseTotal .Greek v0_375 = 13876 := ⟨rfl, rfl⟩

/-- John 8:53 (Pym 82, 8328). -/
def v0_376 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Sigma, .Upsilon],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omega, .Nu],
    [.Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Omicron, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Omicron, .Nu],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_376_pair : verseCount .Greek v0_376 = 82 ∧ verseTotal .Greek v0_376 = 8328 := ⟨rfl, rfl⟩

/-- John 8:54 (Pym 104, 11724). -/
def v0_377 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Omicron, .Xi, .Alpha, .Sigma, .Omega],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Eta],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron],
    [.Delta, .Omicron, .Xi, .Alpha, .Zeta, .Omega, .Nu],
    [.Mu, .Epsilon],
    [.Omicron, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_377_pair : verseCount .Greek v0_377 = 104 ∧ verseTotal .Greek v0_377 = 11724 := ⟨rfl, rfl⟩

/-- John 8:55 (Pym 111, 14111). -/
def v0_378 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Nu, .Omega, .Kappa, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Nu],
    [.Epsilon, .Iota, .Pi, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Omicron, .Mu, .Omicron, .Iota, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Psi, .Epsilon, .Upsilon, .Sigma, .Tau, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .Rho, .Omega]
  ]
theorem v0_378_pair : verseCount .Greek v0_378 = 111 ∧ verseTotal .Greek v0_378 = 14111 := ⟨rfl, rfl⟩

/-- John 8:56 (Pym 65, 4604). -/
def v0_379 : VerseOf .Greek := [
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Eta, .Gamma, .Alpha, .Lambda, .Lambda, .Iota, .Alpha, .Sigma, .Alpha, .Tau, .Omicron],
    [.Iota, .Nu, .Alpha],
    [.Iota, .Delta, .Eta],
    [.Tau, .Eta, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Mu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Chi, .Alpha, .Rho, .Eta]
  ]
theorem v0_379_pair : verseCount .Greek v0_379 = 65 ∧ verseTotal .Greek v0_379 = 4604 := ⟨rfl, rfl⟩

/-- John 8:57 (Pym 65, 7331). -/
def v0_380 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Nu, .Tau, .Eta, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Tau, .Eta],
    [.Omicron, .Upsilon, .Pi, .Omega],
    [.Epsilon, .Chi, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Alpha, .SigmaFinal]
  ]
theorem v0_380_pair : verseCount .Greek v0_380 = 65 ∧ verseTotal .Greek v0_380 = 7331 := ⟨rfl, rfl⟩

/-- John 8:58 (Pym 58, 5096). -/
def v0_381 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Rho, .Iota, .Nu],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota]
  ]
theorem v0_381_pair : verseCount .Greek v0_381 = 58 ∧ verseTotal .Greek v0_381 = 5096 := ⟨rfl, rfl⟩

/-- John 8:59 (Pym 64, 6468). -/
def v0_382 : VerseOf .Greek := [
    [.Eta, .Rho, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Lambda, .Iota, .Theta, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Beta, .Alpha, .Lambda, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa, .Rho, .Upsilon, .Beta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon]
  ]
theorem v0_382_pair : verseCount .Greek v0_382 = 64 ∧ verseTotal .Greek v0_382 = 6468 := ⟨rfl, rfl⟩

/-- John 9:1 (Pym 38, 4246). -/
def v0_383 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Omega, .Nu],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_383_pair : verseCount .Greek v0_383 = 38 ∧ verseTotal .Greek v0_383 = 4246 := ⟨rfl, rfl⟩

/-- John 9:2 (Pym 88, 10062). -/
def v0_384 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Rho, .Alpha, .Beta, .Beta, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .Rho, .Tau, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Eta],
    [.Omicron, .Iota],
    [.Gamma, .Omicron, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Nu, .Eta, .Theta, .Eta]
  ]
theorem v0_384_pair : verseCount .Greek v0_384 = 88 ∧ verseTotal .Greek v0_384 = 10062 := ⟨rfl, rfl⟩

/-- John 9:3 (Pym 80, 10619). -/
def v0_385 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .Rho, .Tau, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Omicron, .Iota],
    [.Gamma, .Omicron, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda],
    [.Iota, .Nu, .Alpha],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Theta, .Eta],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_385_pair : verseCount .Greek v0_385 = 80 ∧ verseTotal .Greek v0_385 = 10619 := ⟨rfl, rfl⟩

/-- John 9:4 (Pym 86, 8706). -/
def v0_386 : VerseOf .Greek := [
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon, .Iota],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Nu, .Upsilon, .Xi],
    [.Omicron, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v0_386_pair : verseCount .Greek v0_386 = 86 ∧ verseTotal .Greek v0_386 = 8706 := ⟨rfl, rfl⟩

/-- John 9:5 (Pym 30, 6641). -/
def v0_387 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega],
    [.Omega],
    [.Phi, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_387_pair : verseCount .Greek v0_387 = 30 ∧ verseTotal .Greek v0_387 = 6641 := ⟨rfl, rfl⟩

/-- John 9:6 (Pym 93, 12022). -/
def v0_388 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Iota, .Pi, .Omega, .Nu],
    [.Epsilon, .Pi, .Tau, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Chi, .Alpha, .Mu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Pi, .Eta, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Tau, .Upsilon, .Sigma, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Chi, .Rho, .Iota, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Eta, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_388_pair : verseCount .Greek v0_388 = 93 ∧ verseTotal .Greek v0_388 = 12022 := ⟨rfl, rfl⟩

/-- John 9:7 (Pym 106, 11042). -/
def v0_389 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon],
    [.Nu, .Iota, .Psi, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Omicron, .Lambda, .Upsilon, .Mu, .Beta, .Eta, .Theta, .Rho, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Iota, .Lambda, .Omega, .Alpha, .Mu],
    [.Omicron],
    [.Epsilon, .Rho, .Mu, .Eta, .Nu, .Epsilon, .Upsilon, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Alpha, .Lambda, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Iota, .Psi, .Alpha, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omega, .Nu]
  ]
theorem v0_389_pair : verseCount .Greek v0_389 = 106 ∧ verseTotal .Greek v0_389 = 11042 := ⟨rfl, rfl⟩

/-- John 9:8 (Pym 98, 11619). -/
def v0_390 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Gamma, .Epsilon, .Iota, .Tau, .Omicron, .Nu, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Theta, .Epsilon, .Omega, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Alpha, .Iota, .Tau, .Eta, .SigmaFinal],
    [.Eta, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Chi],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Alpha, .Iota, .Tau, .Omega, .Nu]
  ]
theorem v0_390_pair : verseCount .Greek v0_390 = 98 ∧ verseTotal .Greek v0_390 = 11619 := ⟨rfl, rfl⟩

/-- John 9:9 (Pym 81, 7972). -/
def v0_391 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Omicron, .Mu, .Omicron, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota]
  ]
theorem v0_391_pair : verseCount .Greek v0_391 = 81 ∧ verseTotal .Greek v0_391 = 7972 := ⟨rfl, rfl⟩

/-- John 9:10 (Pym 39, 6475). -/
def v0_392 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Omega, .SigmaFinal],
    [.Eta, .Nu, .Epsilon, .Omega, .Chi, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .Iota],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Iota]
  ]
theorem v0_392_pair : verseCount .Greek v0_392 = 39 ∧ verseTotal .Greek v0_392 = 6475 := ⟨rfl, rfl⟩

/-- John 9:11 (Pym 150, 15090). -/
def v0_393 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Eta, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Chi, .Rho, .Iota, .Sigma, .Epsilon, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Iota, .Lambda, .Omega, .Alpha, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Iota, .Psi, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Iota, .Psi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Beta, .Lambda, .Epsilon, .Psi, .Alpha]
  ]
theorem v0_393_pair : verseCount .Greek v0_393 = 150 ∧ verseTotal .Greek v0_393 = 15090 := ⟨rfl, rfl⟩

/-- John 9:12 (Pym 39, 3781). -/
def v0_394 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha]
  ]
theorem v0_394_pair : verseCount .Greek v0_394 = 39 ∧ verseTotal .Greek v0_394 = 3781 := ⟨rfl, rfl⟩

/-- John 9:13 (Pym 43, 6692). -/
def v0_395 : VerseOf .Greek := [
    [.Alpha, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .Nu]
  ]
theorem v0_395_pair : verseCount .Greek v0_395 = 43 ∧ verseTotal .Greek v0_395 = 6692 := ⟨rfl, rfl⟩

/-- John 9:14 (Pym 71, 7417). -/
def v0_396 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Eta, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Omega, .Xi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_396_pair : verseCount .Greek v0_396 = 71 ∧ verseTotal .Greek v0_396 = 7417 := ⟨rfl, rfl⟩

/-- John 9:15 (Pym 110, 12879). -/
def v0_397 : VerseOf .Greek := [
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Eta, .Rho, .Omega, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Pi, .Omega, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Beta, .Lambda, .Epsilon, .Psi, .Epsilon, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Eta, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Theta, .Eta, .Kappa, .Epsilon, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Iota, .Psi, .Alpha, .Mu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omega]
  ]
theorem v0_397_pair : verseCount .Greek v0_397 = 110 ∧ verseTotal .Greek v0_397 = 12879 := ⟨rfl, rfl⟩

/-- John 9:16 (Pym 154, 19254). -/
def v0_398 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omega, .Nu],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Tau, .Eta, .Rho, .Epsilon, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Pi, .Omega, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Chi, .Iota, .Sigma, .Mu, .Alpha],
    [.Eta, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_398_pair : verseCount .Greek v0_398 = 154 ∧ verseTotal .Greek v0_398 = 19254 := ⟨rfl, rfl⟩

/-- John 9:17 (Pym 92, 13876). -/
def v0_399 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omega],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omega],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Tau, .Iota],
    [.Sigma, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Nu, .Epsilon, .Omega, .Xi, .Epsilon, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_399_pair : verseCount .Greek v0_399 = 92 ∧ verseTotal .Greek v0_399 = 13876 := ⟨rfl, rfl⟩
