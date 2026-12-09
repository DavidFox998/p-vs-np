/-!
# Steward Counting — Theorem 2c: the εὐθυμέω trap pair (2026-12-08)

The provisional fill (relayed, SBL text via web sources, marked
PROVISIONAL by its author) is now VERIFIED against the frozen
corpus, two ways, 2026-12-08:

- Acts 27:22: 16 words; εὐθυμειν is word 6 of 16 — as filled.
  Verse: 73 letters, total 9,706; stream sum = 9,706 and stream
  length = 73 in the frozen TSV (two-way verification, the same
  check 2a received).
- The word's own stream segment is [5, 400, 9, 400, 40, 5, 10, 50],
  folding to 919 — matching both the provisional fold and the
  banked PHRASE-ROOT family table.

Correction to the provisional record: the family in the frozen NT
is FIVE occurrences, not three — all five verified in the same run,
every value matching the banked family table exactly:
  εὐθυμως 1,854 (Acts 24:10, word 20 of 24) ·
  εὐθυμειν 919 (Acts 27:22, word 6 of 16) ·
  εὐθυμειτε 1,174 (Acts 27:25, word 2 of 15) ·
  εὐθυμοι 934 (Acts 27:36, word 1 of 8) ·
  εὐθυμει 869 (James 5:13, word 6 of 8).
Acts 27:22 stands as the trap pair's occurrence, as filled.

State:
- Phrase side: PROVED here, from the verified forms (below).
- Root side: STATED, NOT PROVED (`Target2c`). It waits for the
  lexicon assignment as data from a named source. Nothing in this
  file defines an assignment or manufactures the inequality.

Note on the relayed Target2c shape: its `lexSource` was an unused
parameter — the name rode beside the Prop, not inside it. Here the
stated target carries no source parameter at all; when the root
side is proved, the source name must ride INSIDE the witness, as
in 2b's `GreekRootWitness`, or it binds nothing.
-/

/-- The full Greek letter type of the frozen table (VALUE-TABLES v1),
    as in Theorem 2. -/
inductive GreekLetter
  | Alpha | Beta | Gamma | Delta | Epsilon | Zeta | Eta | Theta
  | Iota | Kappa | Lambda | Mu | Nu | Xi | Omicron | Pi | Rho
  | Sigma | SigmaFinal | Tau | Upsilon | Phi | Chi | Psi | Omega
  deriving DecidableEq, Repr

/-- The frozen Greek table (isopsephy, VALUE-TABLES v1, 2026-11-27). -/
def greekValue : GreekLetter → Nat
  | .Alpha => 1 | .Beta => 2 | .Gamma => 3 | .Delta => 4
  | .Epsilon => 5 | .Zeta => 7 | .Eta => 8 | .Theta => 9
  | .Iota => 10 | .Kappa => 20 | .Lambda => 30 | .Mu => 40
  | .Nu => 50 | .Xi => 60 | .Omicron => 70 | .Pi => 80
  | .Rho => 100 | .Sigma => 200 | .SigmaFinal => 200
  | .Tau => 300 | .Upsilon => 400 | .Phi => 500 | .Chi => 600
  | .Psi => 700 | .Omega => 800

abbrev Form := List GreekLetter

def formValue : Form → Nat
  | [] => 0
  | l :: ls => greekValue l + formValue ls

/-- The trap pair's two occurrences. -/
inductive Occurrence | Jn621 | Ac2722
  deriving DecidableEq, Repr

/-- Corpus reference and 1-based word position, read from the
    frozen NT TSVs and verified in the run recorded above. -/
def refOf : Occurrence → String × Nat
  | .Jn621 => ("John 6:21", 9)
  | .Ac2722 => ("Acts 27:22", 6)

/-- Surface forms, corpus spelling (accents stripped):
    εὐθέως = ε υ θ ε ω ς; εὐθυμεῖν = ε υ θ υ μ ε ι ν.
    The forms are different lists — that is all the Phrase level
    ever claims. The trap itself lives one level up, in the
    family scan: the ευθυ- string prefix that collects the εὐθύς
    family (εὐθύνατε and kin) also sweeps in εὐθυμέω's forms,
    which are from θυμός. That separation is the root fact,
    Target2c below — not a form fact. -/
def formOf : Occurrence → Form
  | .Jn621 => [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal]
  | .Ac2722 => [.Epsilon, .Upsilon, .Theta, .Upsilon, .Mu, .Epsilon, .Iota, .Nu]

theorem formOf_Jn621_value : formValue (formOf .Jn621) = 1419 := rfl

theorem formOf_Ac2722_value : formValue (formOf .Ac2722) = 919 := rfl

/-- PhraseMatch for one pair of occurrences: same surface form
    standing again. -/
structure PhraseMatch (a b : Occurrence) : Type where
  ne : a ≠ b
  formEq : formOf a = formOf b

/-- Phrase FAIL for one pair: a negation, not a Match instance. -/
def PhraseFail (a b : Occurrence) : Prop :=
  ¬ Nonempty (PhraseMatch a b)

/-- Phrase FAIL, trap pair: εὐθέως (John 6:21) vs εὐθυμεῖν
    (Acts 27:22) — the forms differ, proved from the lists.
    (That the forms differ is NOT the root refusal; it is only
    the phrase fact. The root refusal is Target2c, stated below.) -/
theorem phrase_fail_trap : PhraseFail .Jn621 .Ac2722 := by
  intro h
  obtain ⟨w⟩ := h
  exact (by decide : formOf .Jn621 ≠ formOf .Ac2722) w.formEq

/-! ## Target 2c: STATED, NOT PROVED — the root refusal

Do NOT cite Target2c as a proved result. -/

/-- 2c, stated as a Prop — NOT proved, NOT axiomatised.
    Claim: under the lexicon's own assignment, εὐθέως (John 6:21,
    εὐθύς family) and εὐθυμεῖν (Acts 27:22, θυμός family) carry
    DIFFERENT lexical entries — `lexicalEntry a ≠ lexicalEntry b`
    for the pair. The string scan groups them; the lexicon
    separates them; only the lexicon's data can prove it.
    `lexicalEntry` is a parameter here: this file defines no
    assignment, and no source name is carried until a proof
    supplies one inside its witness. -/
def Target2c (lexicalEntry : Occurrence → String) : Prop :=
  lexicalEntry .Jn621 ≠ lexicalEntry .Ac2722

-- End. Root side awaits the lexicon assignment as data.
