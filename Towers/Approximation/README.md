# Approximation — how well can a hard problem be approximated?

Some problems are hard to solve exactly but easy to solve *nearly* — a delivery route within a few percent of the shortest possible, for example. This area defines the standard vocabulary for that question: approximation ratios, the class APX (problems with a constant-factor approximation), PTAS (schemes that get as close as you like), and gap-preserving reductions (translations between problems that keep the approximation gap intact).

## What's in it

- `ApproximationComplexity.lean` — the definitions: approximation ratios, APX, PTAS, gap-preserving reductions, and the shapes of the PCP theorem and Håstad's inapproximability result, stated in this tree's complexity model.
- `ApproximationCollection.lean` — the index file that gathers the area into the library.

## What is proved here

The definitions themselves, and the small facts that follow from them inside this tree's model. Read the Towers README first for the model finding: this tree's `InP`/`InNP` definitions are loose enough that every language qualifies, so class-level statements proved from them are facts about the definitions, not about approximation in the literature's sense.

## What it is not

The PCP theorem is **not** proved here, and neither is Håstad's 7/8 + ε inapproximability bound for MaxSAT. One former axiom carrying the Håstad statement (`Cert_MaxSAT_Hastad`) was refutable as stated and is quarantined in `Quarantine/ApproximationComplexity.lean`. The statement named `Cert_PCP_Theorem` in the main file has a contentless form (it ends in `True`) and is not cited anywhere as the PCP theorem.
