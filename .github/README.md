# P versus NP — the path through this repository

This repository holds a Lean 4 formalization programme on P versus NP: a proved conditional core, a model finding, and the Worlds programme — an oracle-world construction being built to discharge that core's one hypothesis and stand as an unconditional relativized collapse.

**The gate.** Every claim here stands on the Axiom-Zero gate: Lean/Mathlib pinned at v4.12.0, no axiom beyond the classical trio (propext, Classical.choice, Quot.sound), zero sorry, and a `#print axioms` audit on every cited theorem. A green build alone is never the record.

**Start here.**
- The exposition — [README.md](https://github.com/DavidFox998/p-vs-np/blob/main/README.md) at the root, with its presentation [P1.html](https://davidfox998.github.io/p-vs-np/P1.html): the conditional core, the structural record, and the model finding, as filed (tag `p1-exposition-2026-12-01-v2`, DOI [10.5281/zenodo.24734681](https://doi.org/10.5281/zenodo.24734681)).
- The Close — the last minted state of the full tree (DOI [10.5281/zenodo.25030011](https://doi.org/10.5281/zenodo.25030011)), which states plainly that it does not claim a solution of P vs NP.

**The map.**
- [`worlds/`](https://github.com/DavidFox998/p-vs-np/tree/main/worlds) — the Worlds programme: the oracle model (File 1), the collapse (File 2, still conditional), the frozen TQBF file, and the evaluator machine — 1,814 theorems, Axiom-Zero gated.
- [`Towers/`](https://github.com/DavidFox998/p-vs-np/tree/main/Towers) — the tower libraries: the class definitions and the conditional core's home, tower by tower.
- [`papers/`](https://github.com/DavidFox998/p-vs-np/tree/main/papers) — the papers, as filed.
- [`records/`](https://github.com/DavidFox998/p-vs-np/tree/main/records) — the programme's records and ledgers.
- [`bricks/`](https://github.com/DavidFox998/p-vs-np/tree/main/bricks) — standalone bricks; the John brick is quarantined material, held verbatim and cited as no result.
- [`disj/`](https://github.com/DavidFox998/p-vs-np/tree/main/disj) — the DISJ restricted-model separation, labeled as what it is: a restricted model, not P vs NP.
- [`lindemann/`](https://github.com/DavidFox998/p-vs-np/tree/main/lindemann), [`niven/`](https://github.com/DavidFox998/p-vs-np/tree/main/niven) — side programmes, each with its own record.
- [`scripts/`](https://github.com/DavidFox998/p-vs-np/tree/main/scripts), [`testset/`](https://github.com/DavidFox998/p-vs-np/tree/main/testset) — tooling and test material.
- [`Steward counting/`](https://github.com/DavidFox998/p-vs-np/tree/main/Steward%20counting) — the counting programme and its corpus.
- [`Quarantine/`](https://github.com/DavidFox998/p-vs-np/tree/main/Quarantine) — material removed from the claim set, kept verbatim, excluded from the build.
- [`Seal/`](https://github.com/DavidFox998/p-vs-np/tree/main/Seal) — the seal record of an earlier version, kept as history.

**The road (Worlds, in order).** File 1 banked; File 2 banked in conditional form; the evaluator under construction — DecStage2 (2a) banked 2026-12-21, (2b) in build; then decode stages 3–4, the encode host, the region-step block, the 5j re-fire that closes the evaluator, and L2, the open half of the standard-form bound. Beyond that, the gadget, the tableau, and the decider that discharges File 2 wait on the encoding ruling at the piece 7–9 fork. Files 3–4 and the Track 1 gate follow on the author's word.

**This folder.** `.github/` holds the repository's GitHub Actions configuration — the small automated jobs that run when code is pushed; each workflow is described in `workflows/README.md`. It is plumbing, not mathematics. Automation is not verification: a green check here means a script ran; the record this repository stands on is the gate above.
