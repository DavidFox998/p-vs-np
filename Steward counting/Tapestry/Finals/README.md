# Tapestry — Finals

## What lives here
- TAPESTRY-2026-12-09.md — the Tapestry record; SHA c2826596…
- TAPESTRY-BUILD-RESULTS-2026-12-09.txt — per-file results of the final build run
- LANE-C-WORD-CENSUS-2026-12-08.md — the Lane C wave 1 record; SHA efe4fa3c…
- GATE-REPORTS-LANE-C-AND-TAPESTRY-2026-12-09.md — the gate reports as appended to Beacon's relay (commit 08fa2d22, verified byte-identical); SHA 551d3724…

## How it was built
- Copied byte-identical from the house bank (scripture-pinning) on assembly, hash re-verified after copy — David's direct order: errors and finals live within the repo, not only in the old folder

## How to verify
- `sha256sum` each file against the hashes above and in the assembly record
- The gate these records report: 237 files green, 37,376 pair theorems two ways, sorry 0, no declared axioms
- Path + hash is single source of truth. If a hash differs, stop and report.

## What it does not do
- These are records of gates already run — reading them is not re-running them; re-run from ../PairTheorems/

## Board for this folder
- Finals stand as the closing record of the Tapestry build, 2026-12-09
