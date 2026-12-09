# Theorem 5

## What lives here
- StewardCounting_Theorem5_2Tim316.lean — the 2 Timothy 3:16 entry, capstone `entry_2tim316`; SHA 6bf6e5b8…
- THEOREM5-2TIM316-ENTRY-2026-12-08.md — the entry record: the five verses placed through Pym

## How it was built
- Every word value proved by rfl from the frozen letter streams; all five verses recomputed in-kernel to Pym's pairs exactly
- Gate: build exit 0 in ~3 s; all `#print axioms` checks: no axioms

## How to verify
- `lean StewardCounting_Theorem5_2Tim316.lean` — exit 0
- Verses: 2 Tim 3:16 (99, 9025), 2 Tim 3:17 (56, 5375), John 15:10 (102, 12354), Ali 'Imran 3:31 (62, 5810), 3:32 (47, 1840)
- Path + hash is single source of truth. If a hash differs, stop and report.

## What it does not do
- Hapax and occurrence counts (θεόπνευστος once in the NT, ἐλεγμόν once) are measured record in the .md, not kernel claims

## Board for this folder
- Theorem 5 PROVED (axiom-free) — θεόπνευστος 1389, ἐλεγμόν 203 beside lemma ἐλεγμός 353, ἀγάπη 93, تحبون 466, يحببكم 82, رحيم 258, يحب 20
