# Theorem 1

## What lives here
- StewardCounting_Theorem1a_1b.lean — Theorem 1a (count ≠ sum, restricted subalphabet) and the 1b statement frame; SHA c682be5b…
- StewardCounting_Target1b_PROOF.lean — Target1b PROVED: the 191 separation over the whole corpus, by enumeration; SHA 26665ab7…
- ENUMERATION-TARGET1B-2026-12-08.md — the enumeration record: PASS by two independent methods before the proof was built

## How it was built
- Target1b's corpus is generated from the letter streams through the folds, two-way verified per verse against Pym during generation — never hand-entered pairs
- Gate: build exit 0; `#print axioms target1b_proved` = [propext, Quot.sound]; Theorem 1a axiom-free

## How to verify
- `lean StewardCounting_Target1b_PROOF.lean` — exit 0 (measured 150 s in the assembled tree)
- The declaration is ../../Pinning/DECLARATION-TARGET1B-CORPUS-ENUMERATION-PYM-2026-12-08.md, SHA ed69f63d…
- Path + hash is single source of truth. If a hash differs, stop and report.

## What it does not do
- Theorem 1a's restricted subalphabet is labelled as such in the file; it is not the full Greek table

## Board for this folder
- Theorem 1a PROVED (axiom-free). Target1b PROVED — count 191 in exactly 3 verses, sum 191 in exactly 0
