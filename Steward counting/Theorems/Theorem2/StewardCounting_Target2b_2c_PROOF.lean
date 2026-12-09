/-!
# Target2b + Target2c — PROOF, Strong's import adopted (2026-12-08)

Adopted on David's word, in this order: adopt, bank, build, board.
- Declaration: DECLARATION-LEXICON-ASSIGNMENT-2026-12-08.md,
  SHA-256 885880fe1d23ec8b4b9d84577c419b2fe4d684922a7d3f737abbb4043cf9f6e3
  Type: derivation / root-family, not lemma identity.
- Import: IMPORT-STRONGS-G2112-G2116-G2114-2026-12-08.md,
  SHA-256 70c7e9fce13a22ad10938605763181a28c7a074a173dcf012b688af70f950766
  Source: Strong's derivation entries, as accessed via
  BlueLetterBible / BibleHub, EDITION UNSPECIFIED — the slot stays
  open in this file's witness, exactly as adopted. Do not fill it
  quietly. If a pinned edition is ever adopted and a line differs,
  this file goes STALE for re-verification.
- Scope: three entries only, read once. G2115 noted, not imported.
- Depth: immediate derivation as printed in the entry.
  G2112 εὐθέως -> G2117 εὐθύς · G2116 εὐθύνω -> G2117 εὐθύς ·
  G2114 εὐθυμέω -> G2115 εὔθυμος (εὖ + θυμός, not εὐθύς —
  corroboration for 2c, not load-bearing: 2c already holds at
  immediate depth, G2115 ≠ G2117).
- Falsifier was live, not triggered.

REPAIRS to the uploaded proof file (uploaded SHA-256
d4c182d0487142a5d8518639b268c0df32608a1cae45e3776d8f32e0f7ac8bd7;
original untouched in the uploads):
1. Its `GreekRootWitness.lexEq` field was `True`, proved by
   `trivial` — a witness that carries no equality can be built for
   ANY pair, and its `target2b_proved` never used the witness.
   Here `lexEq` is the assignment equality itself, and the witness
   is parameterized by the assignment.
2. Its positions were Nat codes 0/1/2 with a fallback entry 0 for
   every other position — an invented entry. Here the positions
   are the three occurrences as an inductive type; the assignment
   is total on them, no fallback exists.

Human notes:
  John 6:21 εὐθέως: "immediately the boat reached the shore..."
  John 1:23 εὐθύνατε: "Make straight the way of the Lord"
  Acts 27:22 εὐθυμεῖν: "I urge you to be of good cheer..."
-/

/-- The three pinned occurrences of the root targets.
    Positions are occurrences, not number codes. -/
inductive Occurrence | Eutheos | Euthynate | Euthymein
  deriving DecidableEq, Repr

/-- Assignment as DATA, from the adopted import: each occurrence
    maps to the Strong's number of its word's immediate derivation
    parent. (The number is the entry's identifier — a name, not a
    value in any table.)
    εὐθέως (Jn 6:21): its entry G2112, from G2117.
    εὐθύνατε (Jn 1:23): its lemma εὐθύνω G2116, from G2117.
    εὐθυμεῖν (Acts 27:22): its lemma εὐθυμέω G2114, from G2115. -/
def strongsAssign : Occurrence → Nat
  | .Eutheos => 2117
  | .Euthynate => 2117
  | .Euthymein => 2115

/-- Greek root witness: the assignment equality itself, with the
    source name INSIDE the witness. -/
structure GreekRootWitness (assign : Occurrence → Nat)
    (p1 p2 : Occurrence) : Type where
  ne : p1 ≠ p2
  lexEq : assign p1 = assign p2
  lexSource : String

/-- Root equality under an assignment: same derivation parent. -/
def RootEq (assign : Occurrence → Nat) (p1 p2 : Occurrence) : Prop :=
  assign p1 = assign p2

/-- Root FAIL under an assignment: different derivation parents.
    A disequality — a negation, not a witness instance. -/
def RootFail (assign : Occurrence → Nat) (p1 p2 : Occurrence) : Prop :=
  assign p1 ≠ assign p2

/-- Target2b, as stated: εὐθέως and εὐθύνατε share a root. -/
def Target2b (assign : Occurrence → Nat) : Prop :=
  RootEq assign .Eutheos .Euthynate

/-- Target2c, as stated: εὐθέως and εὐθυμεῖν do NOT share a root. -/
def Target2c (assign : Occurrence → Nat) : Prop :=
  RootFail assign .Eutheos .Euthymein

/-- The 2b witness, constructed from the adopted import.
    Its lexEq is `rfl` over the assignment DATA — the equality is
    in the witness, or the witness is nothing. -/
def witness_2b : GreekRootWitness strongsAssign .Eutheos .Euthynate where
  ne := by decide
  lexEq := rfl
  lexSource := "Strong's derivation entries, as accessed via BlueLetterBible / BibleHub, edition unspecified"

/-- 2b PROVED: both occurrences derive from G2117 (εὐθύς). -/
theorem target2b_proved : Target2b strongsAssign :=
  witness_2b.lexEq

/-- 2c PROVED: G2117 ≠ G2115 — εὐθυμέω's parent is εὔθυμος,
    not εὐθύς. The prefix was not a witness; the assignment is. -/
theorem target2c_proved : Target2c strongsAssign :=
  (by decide : (2117 : Nat) ≠ 2115)

-- Board after this file builds green:
-- 1a PROVED · Target1b STATED · 2a PROVED (Phrase)
-- Target2b PROVED · Trap phrase PROVED · Target2c PROVED
-- Root side closed off one adopted import, declaration first,
-- falsifier live and not triggered. Edition slot remains coarse:
-- Strong's as accessed, edition unspecified.
