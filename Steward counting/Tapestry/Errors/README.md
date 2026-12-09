# Tapestry — Errors

## What lives here
- TAPESTRY-FAILURE-LOG-2026-12-09.md — the failure log, CLOSED; SHA ef490894…

## How it was built
- Eight Quran files OOM-killed in the first parallel build run, each handled individually under David's ruling: a fix may change only elaboration mechanics — never the text, never the statement
- Diagnosis, measured in order: a few hundred letter-constructors in a single definition run the elaborator's memory away, superlinearly; content-independent (synthetic controls explode identically; the same count of Nat literals builds in seconds)
- Fix: the 65 verses over 200 letters defined word by word, verse remaining one verse; the eight files then built individually: 002 in 174 s, 003 in 82, 004 in 113, 005 in 76, 022 in 28, 024 in 41, 033 in 27, 073 in 4

## How to verify
- Read the log; every claim in it is a measured run with its numbers
- The repaired files are in ../PairTheorems/ — their pair theorems are unchanged in statement
- Path + hash is single source of truth. If a hash differs, stop and report.

## What it does not do
- This folder does not hide the failures it records — they are printed here precisely so the gate in Finals/ can be trusted

## Board for this folder
- Failure log CLOSED 2026-12-09 — no open failures; all eight files green in the final run
