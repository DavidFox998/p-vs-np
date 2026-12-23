# Worlds — Track 1: the oracle landscape, and the evaluator machine

This folder is the Worlds pivot (fired by David Fox, 2026-12-09): stop proving separation directly; prove why it is hard. Track 1 is the Baker–Gill–Solovay oracle landscape, built as Lean files in a fixed order — a model of oracle machines, a collapse oracle, its TQBF re-scope, the tableau and toolkit layers, and one large file that is building, layer by layer, a deterministic machine that evaluates quantified Boolean formulas.

Nothing in this folder claims a separation, and nothing here claims `SAT ∉ P`. File 2 is **still conditional**. The evaluator is **not closed**. Those two sentences govern everything below.

## What's in it

- `WorldsModel.lean` — **File 1, the model.** Languages, oracles, oracle machines as finite data (transition table, query states, query table), configurations, bounded runs, and the relativized classes `InP O` / `InNP O` in standard form (the bound is `n^k + k`; the semantic form is kept as `InPSem` with the equivalence proved). Banked, 42 theorems, SHA-256 `8d525e7d…`.
- `WorldsCollapse.lean` — **File 2, the collapse oracle.** The stratified oracle `A` and its correctness, proved outright; the collapse itself is proved *from one named hypothesis*, the `DeciderBrick`: `collapse_of_brick`, `pA_eq_npA_of_brick`, `no_relativizing_of_brick`. Banked in conditional form, 27 theorems, SHA-256 `333c1128…`. The day the brick lands, this file completes by deleting one hypothesis.
- `WorldsCollapseTQBF.lean` — **the TQBF re-scope.** The old oracle read a question through its length alone, and a counting wall (banked in the DeciderBrick analysis) killed its decider; this file re-scopes the oracle as formula truth: `QBF`, `evalQ`, the pairing-code numbering `encodeQ` / `decodeQBF` with its round trip, and the oracle `TQBF` itself. Banked, 15 theorems, SHA-256 `14e13d33…`. **FROZEN — never modify this file.**
- `WorldsTableau.lean` — **the tableau brick, layer 1.** The formula system a tableau is written in: `qAndAll` / `qOrAll` folds with their evaluation characterizations, `qExists` with soundness and completeness, the injective cell-variable allocation `cellVar`, and `setAssign`. Banked, 8 theorems, SHA-256 `e47db887…`. No gadget is defined here; the gadget layer appends to this file by design, at its own gate.
- `WorldsToolkit.lean` — **the machine toolkit, layer 1.** The sequencing law `runDet_add` and the scanner machine with its complete run characterization — the composition machinery every staged machine in the evaluator is built through. Banked, 25 theorems, SHA-256 `c539b7b1…`.
- `WorldsEvaluator.lean` — **the evaluator machine, in layers.** One deterministic table machine that reads a code string for a closed QBF formula and accepts iff the formula is true under `evalQ`; it never queries. Layers 1–4 are closed; layer 5 stands at sub-piece 5i plus the 5j split pieces (the pairing block, the stack discipline, the unpair block) and the decode host in stages (DecStage1 and the F-chain banked; DecStage2 (2a) banked 2026-12-21 — the transport host, capstone `decTransportHost_run`; DecStage2 (2b) banked 2026-12-22 — the outside-preservation supplement and the second embedding host `decHost2`, capstone `decHost2_run`). **1,997 theorems**, 5,577,231 bytes, SHA-256 `b75f57e5…`.

Compiled `.olean` files sit beside the sources. The (2a) gate oleans are banked with the gate record in the audit workspace (`dev/gate2a/`); the (2b) gate files are at `dev/gate2b/`.

## Gate state

Axiom-Zero, at the v4.12.0 pin: build green; sorry census 0, counted two ways; `native_decide` census 0; the axiom audit over the full chained environment reports **1997/1997 theorems trio-only or less** (`propext`, `Classical.choice`, `Quot.sound`), `sorryAx` nowhere. The frozen files above are byte-identical at the hashes stated; they are re-verified after every banking in this folder.

The standard-form run bound stands in two named pieces: **L1 is proved** (`costQ_encodeQ_L1`, delivered with exponent k = 2); the bound remains **open on L2** (per-step table cost and one-step code growth), and is not claimed.

## The path

What feeds this folder: File 1's model is the ground every later file is stated in; the TQBF re-scope supplies the numbering the evaluator reads; the tableau and toolkit layers supply the formula system and the composition law.

What is being built now: **decode stages 3–4** of the decode host, on top of the banked DecStage1, F-chain, (2a) transport host, and (2b) `decHost2`. The (2b) banking carries two rulings, recorded in the module header: the Option 1 Det components (state 90 is a junction mid-run and a sink only at the end on a false read, so `decHost2` carries `single`, `rejectSink`, and the read-conditional `acceptSink` — never the unconditional form, which is false for this machine), and the placement relocation of its fresh state ranges.

The road onward, in the fired order: (2b) → decode stages 3–4 and the decode capstone → the encode host → the stepCL region-step block → the 5j re-fire (the table machine itself; **the evaluator closes when 5j banks**) → L2 → the gadget, the tableau assembly, and the decider (pieces 7–9, **held** until David rules on the encoding fork: the gadget write is not polynomial under the pairing encoding) → the discharge in File 2 → Files 3 and 4 → the Track 1 gate. Tracks 2 and 3 open only on David's word at that gate.

The running record for this folder is the Worlds pivot plan in the audit workspace (`WORLDS-PIVOT-PLAN-2026-12-09.md`), with segment bookkeeping in `dev/DECSTAGE2-STATUS.md`. This state is working-tree only; the last minted state of the programme is the Close (DOI 10.5281/zenodo.25030011).
