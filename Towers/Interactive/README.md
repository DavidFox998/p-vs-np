# Interactive — proofs by conversation

An ordinary proof is a document: one person writes it, another checks it alone. An interactive proof is a conversation: a verifier asks questions — some of them random, so the answers cannot be prepared in advance — and a prover answers. The surprise of the subject is how powerful the conversation is: the famous theorem IP = PSPACE (1990–92) says it reaches exactly the problems solvable with polynomial memory.

This area defines that vocabulary in this tree's model, and works out the algebra of the sum-check protocol, the conversation pattern at the heart of the subject.

## What's in it

- `InteractiveProofs.lean` — the definitions: interactive classes, arithmetization vocabulary, and the shapes of the LFKN and Shamir arguments.
- `SumCheck.lean` — the sum-check protocol's algebra: how a sum over all Boolean inputs splits, round by round.

## What is proved here

- The sum-check algebra in `SumCheck.lean` — the splitting lemmas that decompose a Boolean sum one variable at a time. Small, exact, and genuine.
- Class-level statements in `InteractiveProofs.lean` are proved *inside this tree's model* — and the model is loose (see the Towers README: every language is in PSPACE here, by definition shape). So the statements named after Shamir and Goldwasser–Sipser are true of these definitions and are **not** cited as IP = PSPACE or as the literature results.

## What it is not

IP = PSPACE is not proved in this repository. Nothing here is cited as a formalization of LFKN or Shamir. If a future model repair (a rebuild with runtime-tied definitions, scoped separately) ever makes the real theorem statable, it will be stated then — not back-filled into this record.
