# Computability — what can be computed at all

Before asking what can be computed *quickly* (that is P versus NP), it helps to ask what can be computed *at all*. This area holds the oldest argument in the subject — diagonalization — and the scaffolding of the arithmetical hierarchy, the ladder that classifies problems by how many layers of "for all" and "there exists" their definitions need.

## What's in it

- `Computability.lean` — recognizers (machines that may run forever on a "no" answer), the diagonal argument, and computability vocabulary.
- `ArithmeticalHierarchy.lean` — the Σ/Π hierarchy definitions and their basic shape.
- `ComputabilityCollection.lean` — the index file that gathers the area into the library.

## What is proved here

- `exists_language_escaping_enumeration` — the diagonal argument itself: for every enumeration of languages by strings, some language is not in its range. This is Cantor's argument, it is genuine, it is proved with no axiom beyond the classical trio, and it is in the filing record.

## What it is not

The famous undecidability results are **not** proved here as literature results. The halting problem's scaffolding type is an opaque placeholder; one former certificate (`Cert_Halt_RE`) is proved through a constant recognizer and says nothing about halting; and the former axioms for Rice's theorem and the halting problem's co-recognizability (`Cert_Rice_Theorem`, `Cert_Halt_Not_coRE`) were refutable as stated — their negations compile from this tree's own definitions — and are quarantined in `Quarantine/Computability.lean`. The arithmetical hierarchy's strictness axiom (`Cert_AH_Strict`) is quarantined in `Quarantine/ArithmeticalHierarchy.lean`; the Post-theorem statement in the main file is proved through the loose class model (see the Towers README) and is not cited as Post's theorem.
