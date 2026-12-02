# Continuum — the arithmetic of infinite sizes

How many real numbers are there? More than there are whole numbers — Cantor proved that in 1891 by the diagonal argument. This area is about the sizes of infinite sets (cardinals), the aleph sequence ℵ₀, ℵ₁, ℵ₂, …, the beth sequence ℶ₀, ℶ₁, ℶ₂, … (each beth is the power set of the one before), and König's theorem, which limits how those sizes can grow.

This is the strongest structural mathematics in the tree. It does not depend on the complexity-class model at all, so the model finding in the Towers README does not touch it.

## What's in it

- `CardinalBounds.lean` — cardinal bounds and the aleph/beth machinery.
- `ContinuumHypothesis.lean` — the continuum hypothesis and GCH stated as hypotheses, with what follows from them.
- `KonigTheorem.lean` — König's theorem components.
- `KonigInequality.lean` — the cofinality inequality.
- `ContinuumCollection.lean` — the index file that gathers the area into the library.

## What is proved here

- `konig_summary` — a König/Cantor package: ℵ₀ is below the continuum, the aleph sequence is strictly increasing, with the stated bound components. Proved, no axiom beyond the classical trio. In the filing record.
- `Cert_GCH_Beth_Aleph` — *conditional* on the GCH hypothesis, stated explicitly as a hypothesis (for every n, 2^ℵₙ = ℵₙ₊₁): the beth sequence equals the aleph sequence. Proved, trio-only. In the filing record — as a conditional, which is what it is.

## What it is not

Two items from this area are quarantined in `Quarantine/KonigTheorem.lean`: a König statement whose proof had a genuine gap, and an aleph-sequence statement that turned out to be *false* as stated at limit stages — both kept there word for word, out of the build. The continuum hypothesis itself is neither proved nor disproved here; it appears only as an explicit hypothesis, which is the honest way to use it.
