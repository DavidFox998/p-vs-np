# Theorems

## What lives here
- Theorem1/ — count ≠ sum: Theorem 1a and Target1b, the 191 separation
- Theorem2/ — the εὐθέως pair at Phrase and Root levels, and the trap pair
- Theorem3/ — the Level framework itself
- Theorem4/ — the 301 profile (אֵשׁ)
- Theorem5/ — the 2 Timothy 3:16 entry

## How it was built
- Every theorem a Lean 4 file (pinned 4.12.0), self-contained, proved under the house gate
- Declarations for these theorems are in ../Pinning/

## How to verify
- Build any file with `lean <file>` on Lean 4.12.0; exit 0 is the gate
- Check `#print axioms` on the capstone of each file against its folder README
- Path + hash is single source of truth. If a hash differs, stop and report.

## What it does not do
- This folder does not re-state the declarations — they live in Pinning/, banked before execution

## Board for this folder
- Theorems 1–5 all PROVED; per-folder boards below
