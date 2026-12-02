# ZProtocol — the honesty vocabulary

This small area holds the labels the project uses to talk about its own claims, so that a reader never has to guess how strongly a statement is being made:

- **OPEN** — stated, not known. A conjecture, honestly labelled.
- **CERT** — machine-checked: a Lean theorem whose axiom footprint is the classical trio or less, with the print to show it.
- **CLAIM** — asserted, but not machine-checked to that standard. A claim may still be true; it is simply not a certificate.

Alongside the vocabulary, the area holds a small precision framework — a way of talking about digit-level accuracy that the wider programme uses when it compares computed values against certified intervals.

## What's in it

- `ZProtocolFramework.lean` — the status definitions and the precision framework.
- `ZProtocolCollection.lean` — the index file that gathers the area into the library.

## What is proved here

Small lemmas about the framework's own definitions — for example, that digit precision is monotone (more digits never means less precision). They are exactly what they appear to be: facts about the labelling machinery, proved trio-only.

## What it is not

This area is not a verification engine, and it does not by itself make any other area's claims true. The Axiom-Zero gate that the current record actually stands on — build exit 0, zero axiom declarations, zero real sorrys, and a fresh `#print axioms` on every cited theorem — was run as an audit, by hand and by script, and its results are reported in the presentation (P1.html). The vocabulary here is how the project *talks* about that standard; the standard itself is the prints.
