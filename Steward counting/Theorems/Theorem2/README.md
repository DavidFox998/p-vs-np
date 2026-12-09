# Theorem 2

## What lives here
- StewardCounting_Theorem2.lean — Theorem 2a: the εὐθέως Phrase pair (John 6:21, Matthew 4:20 pass; John 1:23 fails); SHA 96c34d33…
- StewardCounting_Theorem2c.lean — the trap pair: εὐθυμέω at Acts 27:22, stream 919; SHA 95971cdd…
- StewardCounting_Target2b_2c_PROOF.lean — Targets 2b/2c PROVED at Root level under the Strong's assignment; SHA 348e1fd6…
- PHRASE-ROOT-BOUNDARY-2026-12-08.md — the boundary record: Phrase and Root are different levels, and the pair separates them

## How it was built
- Phrase facts are fold equalities on the frozen streams; Root facts rest on the lexicon assignment declared in Pinning/ (Strong's derivation entries, read once)
- Gate: all three files build exit 0, axiom-free

## How to verify
- `lean` each file on 4.12.0 — exit 0
- The assignment's declaration, import, and adoption are in ../../Pinning/
- Path + hash is single source of truth. If a hash differs, stop and report.

## What it does not do
- Root equality here is derivation in Strong's, not a string-prefix fact — εὐθυμέω (from θυμός) is the standing counterexample

## Board for this folder
- Theorem 2a PROVED (Phrase). Target2b PROVED (Root PASS for the εὐθύς family). Target2c PROVED (Root FAIL for εὐθυμέω). Trap phrase PROVED
