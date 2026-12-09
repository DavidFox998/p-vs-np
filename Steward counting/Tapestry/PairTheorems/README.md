# Tapestry — PairTheorems

## What lives here
- 237 Lean files: every book of the three corpora, split into parts of at most 400 verses
- MANIFEST.txt — the per-file verse census the gate checks against

## How it was built
- Each verse is a definition (its word list) plus a pair theorem `⟨rfl, rfl⟩` recomputing it to Pym's (letters, total)
- Verses over 200 letters (65) are defined word by word — each word its own definition, the verse the list of its words; see ../Errors/ for the measured reason
- Gate: all 237 build exit 0 on Lean 4.12.0 (7,442 file-seconds at 24-way parallel on the proving box)

## How to verify
- Count the files: 237. Count the pair theorems two ways: grep over the files, and the MANIFEST sum — both 37,376
- Sorry census 0; declared axioms 0 — grep the folder
- Path + hash is single source of truth. If a hash differs, stop and report.

## What it does not do
- A pair theorem certifies the fold of the frozen stream — it does not certify the edition; editions are banked in ../../Corpus/

## Board for this folder
- PROVED as a set — 37,376 of 37,376 verses in-kernel
