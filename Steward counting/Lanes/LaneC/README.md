# Lane C — Word Census

## What lives here
- LANE-C-WORD-CENSUS-2026-12-08.md — the wave 1 record; SHA efe4fa3c… (the same record also stands in ../../Tapestry/Finals/)

## How it was built
- Wave 1: the occurrence censuses that carry rulings — 191, 301, 1419 per house — as kernel theorems over the word corpora (521,306 words), generated from the frozen streams with per-verse two-way verification
- Gate: all 47 files build exit 0 on Lean 4.12.0; the nine census theorems depend on [propext] only

## How to verify
- In-kernel counts: 191 — Greek 65, Hebrew 228, Arabic 62; 301 — 903 / 377 / 86; 1419 — 44 / 0 / 0 (Greek-only, now a kernel fact)
- Path + hash is single source of truth. If a hash differs, stop and report.

## What it does not do
- Wave 2 (the thirteen Lane B integers' censuses) is not fired — it stands ready on the same machinery at David's word

## Board for this folder
- Lane C wave 1 PROVED 2026-12-08
