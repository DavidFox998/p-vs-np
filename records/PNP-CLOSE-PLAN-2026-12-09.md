# P vs NP CLOSE PLAN — 2026-12-09

Authority: David's orders, main chat, 2026-12-09 09:47 and 09:48 PST.
Talitha makes the plan, arranges and rents the boxes by the methods she deems
best given the P vs NP research. David holds the gate here.
Nothing fired until this plan banks and David gives the word.
Format: path + hash + verdict per step, as Stage 1 / Stage 2.

Standing discipline carried in: no file moves without its hash named first;
working tree only until the gate is green; no commit / push until all stages
bank, per lane discipline; no mint until all P vs NP files are present.

## 1. Vast inventory — measured 2026-12-09 ~09:50 PST

Source box: 64190817 (pnp-bdp-port), ssh9.vast.ai:13474.
Tree: ~/brick1-v412/mathlib4/ (lane files), ~/brick1-v412/ (bricks).
Every hash below was read on the box and re-read on the local bank in this
session; agreement is stated per file, not assumed.

### 1a. Box ↔ local bank, hash-identical (two houses agree)

| File | SHA-256 | Where else |
|---|---|---|
| HermitePoly.lean | 35646e71f186974aee52779760cd29380dd75715db2c4dc6b13509b460040a06 | lane folder |
| HermiteIntegral.lean | c1fc8062a0a70cb960fb70885b58cae4f30c2b95d624509b44f79b9f80c74d84 | lane folder |
| HermiteBound.lean | 479b287c3ab6b9c82c3ee7518ef7884bdb4af50705ab87c4f855c8d4b3219f1e | lane folder |
| HermiteE.lean | 7808a4430c5d0c763d8ab3c0bf4b0425c9715e767b1649da20ee4768bcbd6f14 | lane folder |
| LindemannTransport.lean (2A) | 3a5d8cf78ca4846f2100ce8af27a4c186e465f8615faa7ed94fa108d6a26d053 | lane folder |
| LindemannExp.lean (2B) | 1e350c604079f2db90d83a99a8e068ba57d5c5d351f034f77f9895878927cb48 | lane folder |
| LindemannData.lean (2C-1) | 11668293b506166972d2baae8a21eeccef9a32e8ce4521c2d07efe6903fbaed0 | lane folder |
| LindemannPsi.lean (2C-2) | bf616d250781d494154f25d8a1e9e247de1efeb26a8b6cfc7b604137f4e3a749 | lane folder |
| LindemannInteger.lean (2C-3) | 5d127ec7de34d3003a568fad3b6175c562794e8b52a099c82139fee6c53073a7 | lane folder |
| LindemannBoundC.lean (2C-4) | 44088794e8595517590f9ee379d59ffdf0cab0d1476c9f90fb5c54b311aeae5a | lane folder |
| DisjDefs.lean | f646cfebb7c5b323cc722720d070a0d053092af02b3a4d26751a80cc646ef5c5 | disj-lane (signed) |
| NivenPoly.lean | f3a075eaccd5d21ebf86ddcfe18574def2744e0428248bd12725ad1f99a35deb | niven-lane |
| NivenIntegral.lean | 80ef18cae8705d1197bf954567d4fa4fec1b1a326992c4824961a1ac2465030f | niven-lane |
| NivenPi.lean | b6cf84329aada7b556719798960f1b047aec9710955913abd46fb936b1f313fb | niven-lane |
| Brick1.lean | 2563e863d1ac4f2c07a73c40a5a27299371310b3aae98c784b8033b4e2a70763 | pnp-audit/brick1 |
| Brick2.lean | 60bfb91a1bfe0642e1ffa2f8144342eb3e7871aef3a24061e971db26a58466d9 | pnp-audit/brick2 |
| Brick3.lean | 574ddbebcefa993a66d41273c051ce3abdc390457029e663db3f069ffd2d031d | pnp-audit/brick3 |
| Brick4.lean | 8a14507e1520013e4d60dd6aa88856abcda13b3caf2521dffeb7db98b2dd4f99 | pnp-audit/brick4 |
| Brick5.lean | 58b12bb2fe237b46fcfb0679e47727c0937cff4fba073b07c968e599f3f30c1d | pnp-audit/brick5 |

Lane records (local, hashed): STAGE1-PLAN a00b0e51…, STAGE1-PROGRESS
6c6385ea…, STAGE2-PROGRESS e08e3404…, STAGE2C-PLAN 67325620…,
STAGE2C-BLOCKER-2026-12-09 15d4fc89…, STAGE2C-RESCOPE-PLAN 1f888690…,
disj-lane/DEFINITIONS.md 19a64376….

### 1b. Box-only — nowhere else yet (bank these FIRST, before any box dies)

| File | SHA-256 | Note |
|---|---|---|
| GapNature124.lean | 431fb2fb87d791e5ff239fcd9a4abc87ba642ed59d4eb93739c5e8864b0c9179 | the γ-line working file |
| audit24.lean | 3c3f578fa384fcfd79a8ab1297332393b22ab9ece1f55a00f1fc361ef025e8b2 | today's audit probe |
| probe24–28.lean | on box, hashed at pull-down | today's probes, working files |
| HermitePolyFull.lean | 35646e71… (hash-twin of HermitePoly) | naming is David's call, still open |
| landed412.lean | c474e19db9ee1e39e04b9c5a3b359b9a2246973bdcd6139c44f32e2433804e74 | box root |
| Brick audit/probe working files | ~/brick1-v412/ root, ~90 files | pulled down as one tarball, manifest hashed |

### 1c. Already in GitHub

- DavidFox998/p-vs-np — the exposition (JSP-000002, DOI 10.5281/zenodo.24734681)
  and the steward-counting mirror (742 blobs). No Lindemann / Disj / Niven /
  Brick Lean files are in GitHub yet — verified against the repo README head
  this session; full tree census is landing step 0.
- DavidFox998/steward-counting — canonical, 625 files, assembled and public.

Verdict §1: every load-bearing file is hash-named; the irreplaceable set is
double-housed (box + local) except §1b, which is box-only and banks first.

## 2. GitHub landing

Repo: DavidFox998/p-vs-np. Branch: new lane branch `lane/pnp-close` off main.
Per file, in order: stage → build at pin v4.12.0 → sorry/axiom census →
commit → fetch-back hash verification against §1. Census of the repo tree
before the first commit and after the last.

Landing order:
1. DisjDefs.lean (f646cfeb…) + disj-lane/DEFINITIONS.md — signed first.
2. Stage 1 Hermite: HermitePoly, HermiteIntegral, HermiteBound, HermiteE.
   (HermitePolyFull held out — David's naming call; hash-twin noted in commit.)
3. Niven lane: NivenPoly, NivenIntegral, NivenPi.
4. Stage 2: LindemannTransport (2A), LindemannExp (2B), LindemannData (2C-1),
   LindemannPsi (2C-2), LindemannInteger (2C-3), LindemannBoundC (2C-4).
5. Bricks 1–5 with their measurement verdicts and errata.
6. Lane records: STAGE plans / progress / blocker / re-scope, TARGET-1 record.
7. FINAL, when built and gated: the symmetrized S-files and rebuilt 2C-5.
   This landing completes the tree; only then does the branch merge question
   reach David.

Verdict §2: route named, order named, gate per file named. Nothing pushes
until the plan banks and David gives the word.

## 3. Close checklist — every gap, with its lane

- **Lindemann S-1 data / S-2 psi / S-3 integer over S** — Lindemann lane.
  Re-scope plan banked (STAGE2C-RESCOPE-PLAN, 1f888690…); risks R1 (Galois
  support at the pin), R2 (coeffBoundC factored form), R3 (support size)
  named in advance. Awaiting David's fire.
- **Rebuilt 2C-5 assembly (S-4)** — Lindemann lane. Yields lindemann_exp and
  the capstone transcendental_pi_v4120. Old 2C-5 is DEAD (blocker
  STAGE2C-BLOCKER-2026-12-09, 15d4fc89…): the conjugate bound was false,
  verified in exact arithmetic. Never to be built.
- **Stage 2 record (2D)** — STAGE2-PROGRESS update banking Stage 2 complete,
  after S-4 lands.
- **Disj proof phase** — Disj lane. Definitions signed (f646cfeb…);
  D(DISJ_n) = n + 1 not yet proved. Label stands: a restricted-model
  separation, not P vs NP.
- **Φ-audit** — Φ is FILED (2026-12-08: X = 60/191, §5 = exact count 4, tail
  closed). The audit of the filing against the files is the open gap.
- **γ** — missing. GapNature124.lean (431fb2fb…, §1b) is the γ-line working
  file; it banks at step 0 and the γ gap is named, not filled by this plan.
- **B4** — the load. Currently 0 theorems.
- **Band 23** — locked. Counted once (N = 876,126; minimum 16; three
  argmins; none in the 191-slice). No count runs without David's word.
- **HermitePolyFull naming** — David's call. Hash-twin of HermitePoly.
- **Mint** — held until ALL P vs NP files are present. Blocked today by:
  S-files + rebuilt 2C-5 absent, Disj proof phase unrun, γ missing,
  B4 at 0 theorems, Φ-audit open.

Verdict §3: eight gaps named, each with a lane and a state. None hidden.

## 4. Close test — what counts as a true P vs NP close off these files

Counts (ALL required):
- The complete tree in GitHub at the §1/§3 hashes, fetch-back verified.
- lake build green at the v4.12.0 pin, exit 0.
- Sorry census 0 (real sorrys; string-literal tokens listed separately).
- #print axioms trio-only (propext, Classical.choice, Quot.sound) on EVERY
  cited theorem; no Cert_ axioms, no native_decide footprints.
- Two-house agreement on every hash: box / local bank / GitHub.
- Each §3 gap either closed by a gated file or carried in the open with its
  refusal printed — a close with named refusals is a close; a close with
  hidden gaps is not.

Does NOT count: one house measured alone; a board line; a draft; a relayed
confirmation; a build green with axioms beyond the trio.

Verdict §4: the test is mechanical and checkable by anyone with the repo.

## 5. Standing — in the open, with records

- P vs NP: MAIN PRIORITY TODAY. Separation NOT proved; nothing in the house
  claims otherwise (evidence review, 2026-12-06; Path B closed honestly).
- Steward counting: ASSEMBLED, public, canonical (625 files) + p-vs-np
  mirror (742 blobs). Tapestry 37,376 pair theorems, sorry 0, axioms 0.
  Theorems 1–5 PROVED in-tree; Target 1b fold re-run green.
- Lindemann lane: Stage 1 COMPLETE. Stage 2: 2A LANDED, 2B LANDED,
  2C-1/2/3 LANDED, 2C-4 analytic core LANDED (44088794…). Re-scoped once on
  a proved blocker. S-files + rebuilt 2C-5 awaiting fire.
- Disj lane: definitions SIGNED OFF (f646cfeb…). Proof phase awaiting word.
- P4 rename: SETTLED, all 10 files, import-lines-only, ready to land (BSD pipe).
- Φ: FILED. γ: missing. B4: 0 theorems, the load. Band 23: locked, counted.
- Mint / filing / cut: held.

Verdict §5: what blocks mint today is exactly §3's list — nothing else,
nothing less.

## 6. Pipeline after P vs NP — the box arrangement (David's 09:48 authority)

David's word: "You can kill all boxes, rearrange boxes, anything you need to
make yang mills as efficient as possible."

Sequence (no box dies while its own line is mid-landing):
1. BSD closes today (GZ room; File 3 landing executing) → BSD boxes release.
2. §1b banks, §2 lands → 64190817 releases.
3. Kill list, as each line closes: 64196212 (Box 1), 64342911 (S3),
   64806011 (gate-yard), 64190817 (after landing), and 64308422 (old Box 2 —
   already exited; destroy the husk so its queued start can never fire
   and bill).
4. KEPT: 62989492 Stieltjes ($0.0967/hr) — survivor-designate, hosts the
   live Ophanim Comptometer API. Killing it buys Yang–Mills nothing and
   kills the API. David's word overrides this line if he says otherwise.
5. Yang–Mills fleet, rented fresh by Talitha: two high-core CPU boxes
   (128-core EPYC class — the 64806011 lesson: $0.1424/hr outbuilt the
   $0.28/hr boxes), baked BEFORE the first fire: toolchain pin + Mathlib
   cache resident + yang-mills-gap tree staged + full census of the 125
   files (build / sorry / axiom state) banked before any fix round.
   Mass-gap core first. Nightly inventory + tarball banking automated, so
   any box can die and be rebuilt same-day, as the yard was.
   Target burn ≈ $0.30/hr against today's $0.987/hr running — the savings
   roughly triple the runway on the $58.84 credit read 2026-12-09 09:31 PST.
6. Hodge follows Yang–Mills on the same fleet pattern. Not before.

Verdict §6: arrangement named, kill order named, keep named with its reason.
Execution waits on the same gate as §§1–5: plan banked, David's word.
