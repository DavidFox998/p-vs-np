# Lane A — Gate of Every Book

## What lives here
- LANE-A-GATE-OF-EVERY-BOOK-2026-12-08.md — the gate report; SHA f882c521…

## How it was built
- Placement by rule: the first verse of every book file in the frozen corpora — 180 gates (27 NT, 39 Tanakh, 114 surahs)
- Gate: build exit 0 in 36 s on Lean 4.12.0, sorry 0, no declared axioms; spot-checked gates depend on no axioms

## How to verify
- Gate pairs: Matthew 1:1 (45, 6274); Genesis 1:1 (28, 2701); Al-Fatiha 1:1 (19, 786); An-Nas 114:1 (33, 2039)
- Path + hash is single source of truth. If a hash differs, stop and report.

## What it does not do
- Lane A proves the gates — the full per-verse Tapestry is in ../../Tapestry/

## Board for this folder
- Lane A PROVED (axiom-free)
