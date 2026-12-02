# Space — computation measured by memory

Time is one budget; memory is another. This area is about the second one: problems sorted by how much workspace they need, from logarithmic memory (L, NL) up to polynomial memory (PSPACE). Two classical results live here. Savitch's theorem (1970) says guessing saves at most a squaring of memory. The Immerman–Szelepcsényi theorem (1987–88) says that for memory-bounded guessing, proving "there is no path" is exactly as easy as finding one (NL = coNL).

## What's in it

- `Savitch.lean` — reachability in a graph, and the midpoint-splitting fact at the heart of Savitch's argument.
- `SpaceComplexity.lean` — the space-class definitions (DSPACE, NSPACE, L, NL, PSPACE) in this tree's model, and class-level statements built on them.
- `LadnerTheorem.lean` — padding arguments and the shape of Ladner's theorem (if P ≠ NP, problems exist that are neither in P nor NP-complete).
- `SpaceCollection.lean` — the index file that gathers the area into the library.

## What is proved here

- `savitch_squaring` — reachability in m + n steps splits at a midpoint: you can get from a to c in m + n steps exactly when some middle point b is reachable in m steps with c reachable from b in n. This is the genuine combinatorial core of Savitch's argument, proved for an abstract relation, no axiom beyond propext. In the filing record.

## What it is not

The named theorems — Savitch's NSPACE ⊆ DSPACE², Immerman–Szelepcsényi, Ladner — are present as statements whose proofs run through this tree's loose class model (see the Towers README: in this model the space classes are universal, so the statements hold by the definitions' shape). They are **not** cited anywhere as the literature results. The space hierarchy axiom was refutable as stated and is quarantined in `Quarantine/Hierarchy.lean`.
