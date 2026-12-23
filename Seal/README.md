# Seal — the seal files, and what they are now

A seal, in the ordinary sense, is the wax stamp on a letter: it shows that a particular version of a document is the version that was sent. This folder holds the seal artifacts of an earlier version of this repository — lists of axioms, theorem counts, and sorry counts, with a signature and a timestamp, made when the tree was in its pre-audit state (the `v1.1` era).

They are kept here as history. **They are not current for the present tree, and nothing in the current record rests on them.** The audit found each of them stale in a specific way, listed below — that staleness is part of the project's doc debt, recorded openly rather than quietly rewritten.

## What's in it

- `AXIOMS.txt` — the earlier era's axiom list. Stale: it names certificate axioms that the Axiom-Zero pass has since proved, removed, or quarantined. The present tree has **zero** axiom declarations.
- `BRICKS.txt` — the earlier era's theorem count (237). Stale: the audited head's count is 332 declarations under `Towers/`, and neither number is the filing's measure of anything. Re-measured 2026-12-22 on the present tree, like for like (theorems and lemmas in the 39 build modules): **336** — the count has gone up by four since the audited head. The whole folder now holds 743 declarations of all kinds across 44 files, the five standalone files (`ModelRepair_B1`, `SAT_B2`, `Eutheos_B3`, `Separation_B4`, `Eutheos1419`) included.
- `SORRYS.txt` — the earlier era's sorry list. Stale by exactly four: the audit found four real `sorry`s it did not list (all in the old `ConductorHash.lean`; two were later proved, two quarantined). The present tree has **zero** real sorrys.
- `SHA256.asc` — a signature over the seal data, from the earlier era.
- `TIMESTAMP.txt` — the earlier era's timestamp record.

## What the current record rests on instead

Not on this folder. The Axiom-Zero gate, run on the present tree: `lake build Towers` exit 0 across all 39 modules; zero axiom declarations; zero real sorrys (comment and string-literal tokens counted separately); a fresh `#print axioms` for every theorem the filing cites, each at the classical trio or less. Those results are stated in the presentation (P1.html at the repo root) and fixed by the version tag and DOI on the repo README.

## What it is not

This folder is not a lock, a CI gate, or a certificate for the current version, and its files should not be quoted as describing the current tree. If the seal artifacts are ever regenerated for the Axiom-Zero tree, they will be regenerated as a separate, dated act — the present files stay as they are, as the record of what the earlier version claimed.
