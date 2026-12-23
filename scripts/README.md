# Scripts — the axiom-audit scripts for the Path B units

Four small Lean files whose whole job is `#print axioms`: each imports one of the Path B units in `../Towers/PvsNP/` and prints the axiom footprint of that unit's named theorems, so the unit's Axiom-Zero standing is a print, not an assertion. They are audit scripts — run them with the repo's Lean toolchain at the v4.12.0 pin, with the unit files on the path; they are not part of the library build themselves, and they prove nothing on their own.

## What's in it

- `print_axioms_ModelRepair_B1.lean` — the footprint of the repaired model's gates: `exists_language_notInP_repaired`, `P_repaired_subset_NP_repaired`, `old_model_degenerate`, and the run-monotonicity and consistency lemmas beneath them.
- `print_axioms_SAT_B2.lean` — the footprint of the rebuilt SAT: the evaluator congruence lemmas, `checker_true_iff`, the decode steps, and the certificate-prefix facts.
- `print_axioms_Eutheos_B3.lean` — the footprint of the Eutheos unit: the isopsephia expansion, `factor_1419`, `sphenic_1419`, the σ facts, and the Brothers-35 facts (length, nodup, residue, popcount, minimum, head).
- `print_axioms_Separation_B4.lean` — the footprint of `separation_goal_B4` and the three barrier statements. Note what a print can and cannot say here: B4's separation goal is a stated `Prop`, **not proved**, and its barrier statements are `True`-valued as written — the script exists so that state is checkable, not to dress it.

## The path

These scripts are the standing spot-check for the Path B units described in `../papers/README.md` (the separation programme record) and housed in `../Towers/PvsNP/`. The gate they serve is the house standard: a theorem is CERT when its print shows the classical trio (`propext`, `Classical.choice`, `Quot.sound`) or less, with `sorryAx` nowhere — the vocabulary is defined in `../Towers/ZProtocol/`.
