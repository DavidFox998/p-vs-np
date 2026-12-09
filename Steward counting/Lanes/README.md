# Lanes

## What lives here
- LaneA/ — Gate of Every Book: the first verse of every book, in-kernel
- LaneB/ — the Profile Series: thirteen integers profiled in Theorem 4's shape
- LaneC/ — the Word Census: occurrence censuses as kernel theorems

## How it was built
- The lanes are the proving-ground runs on the Tapestry's frame — placement by rule, no choosing
- Their gate reports are the records banked in the house bank (scripture-pinning); the relay copies were verified byte-identical (Beacon relay, commits 7620010f and 08fa2d22)

## How to verify
- Each lane folder holds its gate report; the Lean files themselves live in the house bank, and the Tapestry they stand on is in ../Tapestry/
- Path + hash is single source of truth. If a hash differs, stop and report.

## What it does not do
- The lanes do not add theorems to the canonical repo's board — they are reported here, beside the assembly point

## Board for this folder
- Lane A PROVED (axiom-free). Lane B PROVED (13 profiles). Lane C wave 1 PROVED (191/301/1419 censuses, [propext] only)
