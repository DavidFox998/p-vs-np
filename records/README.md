# Records — the lanes' own paper trail

The plans, pins, progress logs, and blocker records that the December 2026 lanes ran under. These are working records, written as the work went: a plan states what was fired and under whose word, a progress log states what landed and at what hash, and a blocker names the exact step where a route failed. They are kept because the programme's claims are only as good as the trail behind them.

Most of this folder is the Lindemann lane's record (`../lindemann/`); two documents belong to the wider Close programme.

## What's in it

- `PNP-CLOSE-PLAN-2026-12-09.md` — the Close plan (David's orders, 2026-12-09): the sequence the lanes fired in, in the house format — path, hash, verdict per step.
- `TARGET-1-DISJ-2026-12-08.md` — the Target 1 pin (David's live word, 2026-12-08): the disjointness lane's definitions and theorem statement, pinned before execution. The lane itself is `../disj/`.
- `STAGE1-PLAN.md` — Lindemann Stage 1 plan (HERMITE: e transcendental), fired 2026-12-06.
- `STAGE1-PROGRESS.md` — the Stage 1 log: **Stage 1 complete, banked 2026-12-08** — all four files landed whole, with their hashes, closing at `transcendental_e_v4120`, trio-only, zero sorry.
- `STAGE2-PROGRESS.md` — the Stage 2 log (π transcendental, re-scoped 2026-12-08): **Stage 2 complete, 2026-12-09** — the 2A/2B files, the 2C build, and the symmetrized S-1 to S-4 files all landed build-green at the pin, closing at `transcendental_pi_v4120`.
- `STAGE2C-PLAN.md` — the original File 2C plan (the single-exponent Lindemann build), fired 2026-12-09.
- `STAGE2C-BLOCKER-2026-12-09.md` — the blocker found the same day: the 2C-5 assembly as planned cannot close; the failure is in the plan's bound step, not in any landed file. 2C-1 to 2C-3 landed and stand.
- `STAGE2C-RESCOPE-PLAN.md` — the re-scope (David's decision, 2026-12-09): the symmetrized (Baker/Evertse) route that replaced the blocked assembly — 2C-4 analytic core first, then the S-files. This is the route Stage 2 actually completed by.

## The path

Read this folder as the evidence layer for `../lindemann/` and `../disj/`: every stage verdict quoted in those folders' READMEs is stated in these documents, with dates and hashes. The Worlds lane keeps its own record in the audit workspace (`WORLDS-PIVOT-PLAN-2026-12-09.md` and `dev/DECSTAGE2-STATUS.md`); the Close itself is minted (DOI 10.5281/zenodo.25030011). Records are not edited after the fact — a route that died stays in the record as dead, next to the route that replaced it.
