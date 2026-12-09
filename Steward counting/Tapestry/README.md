# Tapestry

## What lives here
- Pym/ — the pin index every pair theorem is recomputed to
- PairTheorems/ — 237 Lean files, 37,376 pair theorems, MANIFEST.txt
- Errors/ — the failure log, closed
- Finals/ — the Tapestry record and gate reports

## How it was built
- Generated from the frozen letter streams; every verse two-way verified against Pym during generation, abort on mismatch
- Gate (2026-12-09, Lean 4.12.0): 237/237 files build exit 0; pair theorems counted two ways at exactly 37,376; sorry 0; no declared axioms; spot-checked pairs (Matthew 1:1, Genesis 1:1, Quran 73:20, Quran 2:282) depend on no axioms

## How to verify
- Count pair theorems: `grep -c 'theorem.*_pair' PairTheorems/*.lean` sums to 37,376; the MANIFEST verse sum agrees
- Rebuild any file with `lean <file>`; add `#print axioms v…_pair` to a copy to check its footprint
- Path + hash is single source of truth. If a hash differs, stop and report.

## What it does not do
- This folder does not re-prove the theorems that cite it — Target1b and the profiles carry their own proofs in Theorems/

## Board for this folder
- The Tapestry PROVED — all 237 files green; the eight first-run failures are closed in Errors/
