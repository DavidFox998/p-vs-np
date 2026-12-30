# Path B — the separation programme record

**What this is.** A complete, dated record of an attempt to separate P from NP, run paper-first under a single rule: every route is written down before it is believed, every route closes with a verdict, and a miss is recorded at the exact step where it occurs. **No separation was proved.** What the programme produced instead is a map: four full papers, four scouts, and one consequence map, in which each standard route to a separation is tested against one target and its failure step is named. Negative results with named failure steps are a recognised genre in this field — the barrier literature (relativization, natural proofs, algebrization) is built from them — and this record is offered in that spirit.

**Standing results of the programme**

- **EutheosLanguage ∈ AC0, hence ∈ P** — proved on paper in Paper 1; the language is retired as a separator.
- **EutheosDesc ∈ NP, unproved outside P** — the surviving target: { (x, 1^s) : K_arith(x) ≤ s }, membership in NP by a B3-style arithmetic-description verifier. Well-posed, still open.
- **Two banked consequences** (Consequence Map): if P ≠ NP, then every propositional proof system, Extended Frege included, has superpolynomial lower bounds on *some* tautology family (Cook–Reckhow; existence only, the family unnamed); and **P ≠ NP does not imply one-way functions** — OWFs require average-case hardness of distributional NP (Impagliazzo–Levin), a strictly stronger assumption.
- **A measured property of the terrain:** in every route examined, in both directions, structure and cost vary independently. Every proved bridge in the field is cost⇒cost (Williams), crypto-priced (Krajíček–Pudlák — which buys ¬feasible-interpolation, never a lower bound), or wrong-shore (Karchmer–Wigderson, PCP).

**The documents, in programme order**

| Document | Route | Verdict |
|---|---|---|
| [PAPER-1-B-WILLIAMS.md](PAPER-1-B-WILLIAMS.md) | Williams-style circuit lower bounds | MISS at B.3.4 (landing) and B.4.3 (algebrization); proves EutheosLanguage ∈ AC0 |
| [PAPER-2-A-META-COMPLEXITY.md](PAPER-2-A-META-COMPLEXITY.md) | Meta-complexity (Kt / MCSP) | MISS at A.3 and A.4; replaces the target with EutheosDesc |
| [PAPER-3-D-PROOF-COMPLEXITY.md](PAPER-3-D-PROOF-COMPLEXITY.md) | Proof complexity (Extended Frege) | MISS at D.3 Step 2 — no EF lower bound is known for any family; interpolation route blocked by Krajíček–Pudlák |
| [PAPER-4-C-GCT.md](PAPER-4-C-GCT.md) | Geometric Complexity Theory | MISS at C.1 — the target has no symmetry group for GCT to grip |
| [SCOUT-CDE.md](SCOUT-CDE.md) | Scout: new symmetric target / crypto programme / other methods | No bullet — all tracks MISS |
| [SCALING-SCOUT.md](SCALING-SCOUT.md) | Scout: the scaling ratio r = s / log₂(x) | No bullet — the four walls are method-shaped, not instance-shaped; they stand at every r |
| [MATRIX-SCOUT.md](MATRIX-SCOUT.md) | Scout: methods × targets (M6×T1, M3×T3) | No bullet — M6×T1 passes every target gate and misses on the missing bridge from structure to cost |
| [BRIDGE-HUNT.md](BRIDGE-HUNT.md) | Hunt: structure ⇒ cost bridges (B1–B7) | No bullet — includes a post-hunt erratum sharpening B3 |
| [CONSEQUENCE-MAP.md](CONSEQUENCE-MAP.md) | Map: cost ⇒ structure consequences (C1–C5) | Map complete — two consequences banked (above) |
| [ORDER.md](ORDER.md) | The programme log: locked order, verdicts, storage record | — |
| [POLICY.md](POLICY.md) | The programme's policy language and reopen condition | — |

**Reopen condition.** The programme stays closed unless one of two things appears: a new *method* (not a new scale, target variant, or recombination of the above), or a *bridge* — a theorem-form link from a cost-free structural fact to an unconditional cost fact. A bridge of exactly that shape, for an NP language, would itself be a separation; the hunts above establish that none currently in the field has that shape.

**Repairs and future directions**

- **BDP Phase Reversal repair (in progress).** The Bounded Dual Pair module of the Opera Numerorum ensemble (`BDP_PhaseReversal.lean`, June 13 version) carries an audit footer claiming a classical-trio axiom footprint for the whole module. Inspection on 2026-12-04 found the footer's claim stronger than its proofs: three `native_decide` calls — one in `anomaly_291`, two inside `Cert_m_boundary` — put `Lean.ofReduceBool` in the footprint of those two certificates, which the Axiom-Zero gate (no axiom beyond propext / Classical.choice / Quot.sound; no `native_decide`) names as a failure. The module's header is accurate — it lists as closed exactly the three Machin-proved certificates (`Cert_lemma2`, `Cert_llm_trunc`, `Cert_phase_reversal`) and omits the two affected ones. A repair replacing the three calls with kernel-clean proofs was ordered the same day, handed-over copy first, repo copies untouched until the repaired copy passes a full `#print axioms` census. Status at this writing: **repair in verification** — the file does not compile against this repo's Mathlib v4.12.0 pin (80 errors, API drift), so the repair is being verified against the Mathlib the file was written for. The defect, the repair, and its outcome will be recorded here when the census lands; until then the module is cited as a record, not as a trio-only proof.
- **Future directions.** (i) The reopen condition above governs any new separation attempt. (ii) The field-level problem this record points at is a *named-family* Extended Frege lower bound: the consequence map banks only the Cook–Reckhow existence statement, and no named family — ours or anyone's — currently has one. (iii) The consequence direction (assume hardness, derive structure) is where live theorems exist and remains open for development on its own merits. (iv) The B4 separation goal stands stated in Lean (`Towers/PvsNP/Separation_B4.lean`), unproved, as the programme's standing target statement.

**Relation to the rest of this repo.** Path A (the exposition filed as JSP-000002) is untouched by this record. The Path B Lean units — the repaired model (B1), SAT in NP (B2), the Eutheos language in NP (B3), and the stated separation goal with barrier check (B4, separation **not** proved) — are in `Towers/PvsNP/` on main at `8a3ab68`. These papers are the paper record that programme produced; no Lean file exists for any separation claim, because no paper passed its gates.

**Provenance.** Each document was timestamped and hash-locked on completion, 2026-12-04 (America/Los_Angeles). SHA-256 of the files as published here:

```
02a2f2aa593eb7414ab0a1acf561af08ef0f1f20a613103d5bcbddbbc105ddf1  BRIDGE-HUNT.md
131988f07242b49ac794f944ff85d1ce006f6905664f09a6823b5358d1123ca4  CONSEQUENCE-MAP.md
e5c18080748624b0ab74a1cb6d81d71f78fac6f5fd46588e0018469c933973e3  MATRIX-SCOUT.md
999b362f2dea2a25daabec52738e5705f56382279837a7ab66581adaffa6fdac  ORDER.md
188838ed25fe4283328c22c2bb38b0944d9f2be10b807566d877e2be4cbaaa40  PAPER-1-B-WILLIAMS.md
3b66900d2bee9a32b0f17f61727bb953c4a5ee80157680a19fc9dfe1996cf7c8  PAPER-2-A-META-COMPLEXITY.md
ca7adcfa8d9edf23d6c37207e9144951096c2f4d81177473fa72c8f0a00254fb  PAPER-3-D-PROOF-COMPLEXITY.md
b28593d4bf9e29cc2e63cdcbfde33872abdee9d37ddda0d54cffece5c118fda5  PAPER-4-C-GCT.md
d6ea12ad483fa50cecc13ddc40c7c8dca62fcd23493a8d50b72c90ea0d7cf97a  POLICY.md
f59aec6fe0664af5cf4c1b1dd6e2dd2e22272666d228ccd1f87dd46cef295ae1  SCALING-SCOUT.md
42cf6351170fde04965c7e76df7ae2e3bdb1e7aed962dfb3fcef18f2d2bf380c  SCOUT-CDE.md
```

**Added 2026-12-28.** One later document is filed in this folder, the repo's design-record folder, though it belongs to the Worlds evaluator programme rather than Path B: the encode-host design note (the six design decisions for the `encHost` machine, fixed 2026-12-28; the build it authorizes is recorded in the evaluator's own status record, not here). SHA-256:

```
0efb10d76b5dad6047ddc042fcda959a42aa6c1efcbbc2868f7eee1284515b40  ENCODE-HOST-DESIGN-2026-12-28.md (as filed 2026-12-28)
faa3bc2be6fc0d37…  ENCODE-HOST-DESIGN-2026-12-28.md (superseded: with the 2026-12-28/29 amendments — strengthened H0E, re-ordered consumption)
604ff3849c5ec4aa…  ENCODE-HOST-DESIGN-2026-12-28.md (current: with the 2026-12-29 D3/D4 length-form amendment — hzΛ and encHost_exitPkg in finite-tape form, RULE TAIL-FORM (b))
801be49b273db7dd…  REGION-STEP-DESIGN-ORDER-FOR-CLAUDE-2026-12-29.md (the region-step design commission, 2026-12-29)
```

**Added 2026-12-29.** The remaining inputs of the region-step commission, staged so the commission's input set is complete in this repo: the decode host's design note (one redaction — a bench id/endpoint in its provenance header; design content unchanged), the decode capstone source verbatim, and an extract carrying Updates 60, 66 and 71 of the evaluator status record verbatim (the full status file is an operational record and is not published; the extract stands in for it for the commission's purposes). SHA-256 and byte sizes:

```
4e324b9d33fb1aa53844108b32e7b107a10ed8873a281b14904255ccdd2e0f26  DECODE-HOST-DESIGN-2026-12-16.md (5966 bytes, as staged)
babecbec0c350ff7ee4e09294f5f1a157c2b70ee397fcb9b103e13db1bc50919  DecCap.lean (19646 bytes, verbatim; superseded by the repaired copy below)
f448a8756e044312…  DecCap.lean (22157 bytes, current: repaired under RULE TAIL-FORM (b) — hz0 in finite-tape form; gated, DECSTAGE2-STATUS Updates 98–101)
22c9903df90e8858df3271166f8e958ebceac2bee57cab5cc4f2cd93e52b7612  REGION-STEP-INPUTS-EXTRACT-2026-12-29.md (as staged, 13828 bytes; superseded by the redacted copy below)
817f0e077399a46a7f6c8bba3f740c06cd3d67a0226ef250fd05c4078e422936  REGION-STEP-INPUTS-EXTRACT-2026-12-29.md (14211 bytes, current: bench endpoint redacted, redaction disclosed in the file)
```

**Added 2026-12-30.** The tail census the (b) ruling was made on, staged for the resumed region-step design pass (sites B1, B2, D1, D3, D4, NE-3 are cited by the length-form addendum):

```
d924071c89f6acf0…  TAIL-CENSUS-2026-12-29.md (23380 bytes)
```

**Added 2026-12-30.** The EncD design commission (David's fire: "Lets get it designed and built"): the order fixing the five pins U1–U5 of DECSTAGE2-STATUS Update 102, and its inputs extract (Updates 67, 71, 102 verbatim; two bench-endpoint strings redacted, disclosed in the extract). The encode design note above, at its amended hash, is the commission's layout contract.

```
49d336423cccbbc3…  ENCD-DESIGN-ORDER-FOR-CLAUDE-2026-12-29.md
06207ffd7325ec8b…  ENCD-INPUTS-EXTRACT-2026-12-29.md (27770 bytes)
```

Author: Fox, David — ORCID 0009-0008-1290-6105.
