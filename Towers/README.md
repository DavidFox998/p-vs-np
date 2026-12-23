# Towers — the Lean library

**Lean 4.12.0 · Mathlib v4.12.0 · 39 modules · build exit 0 · 0 axiom declarations · 0 real sorrys**

This folder is the library — the exposition-era Lean library, in eleven areas. A "tower" is one area of mathematics, kept in its own subfolder with its own README. (Lean code also lives in the later lanes at the repo root — `worlds/`, `bricks/`, `disj/`, `lindemann/`, `niven/` — each with its own README and its own gate record; this page maps the library only.)

Read this page the way you would read the presentation (P1.html at the repo root): what is proved, what is a finding about our own model, what is quarantined, what is still open. Every area below is described in those terms, because the audit read every area in those terms.

## The one finding that shapes this whole map

The class definitions at the centre of this library — `InP` and `InNP`, in `PvsNP/Complexity.lean` — are loose. They ask for *some* Boolean function that agrees with membership and *some* polynomial bound, but the bound is never tied to the function's runtime. The classical membership function therefore always qualifies, and the library itself proves it: `InP L` and `InNP L` hold for **every** language L (`InP_universal`, `InNP_universal`, each proved with no axiom beyond the classical trio).

That single fact sorts the whole library into three honest piles:

- **Proved, and meant as mathematics** — the conditional core, and the structural theorems (counting, reachability, fixed points, diagonalization, cardinal arithmetic, small arithmetic facts). These are in the filing record.
- **Proved, but only about our own definitions** — theorems whose proofs run through the looseness above. They are true, they compile trio-only, and they are *not* the famous results their names suggest. No README in this tree cites them as literature results.
- **Quarantined** — 19 former axioms and everything that depended on them (41 items) were moved, word for word, into `Quarantine/` at the repo root. They are not part of the build and not part of the filing. Ten of the 19 axioms are refutable as stated — their negations compile from the definitions above.

## Map — the eleven areas

| # | Area | What it holds | State, in one line |
|---|------|---------------|--------------------|
| 1 | **[Common](Common/README.md)** | The conductor constants for N = 143 | Proved small arithmetic (φ(143) = 120 by kernel computation) |
| 2 | **[PvsNP](PvsNP/README.md)** | The definitions, the conditional core, the ConductorHash checker | The centre: core proved as an implication; model loose (above); barrier material quarantined or vacuous |
| 3 | **[BSD](BSD/README.md)** | A guest module from the BSD programme | Small arithmetic facts proved (minimal polynomial, discriminant); the rest is stated data |
| 4 | **[Approximation](Approximation/README.md)** | Approximation classes, gap reductions | Definitions stand; the PCP/Håstad content is not proved here |
| 5 | **[Computability](Computability/README.md)** | Diagonalization, arithmetical hierarchy | The diagonal argument is genuine; the named undecidability certificates are quarantined or contentless |
| 6 | **[Continuum](Continuum/README.md)** | Cardinal arithmetic, König, GCH | The strongest structural mathematics in the tree; two König items quarantined |
| 7 | **[Interactive](Interactive/README.md)** | Interactive-proof definitions, sum-check | The sum-check algebra is genuine; IP = PSPACE is not proved here |
| 8 | **[Probabilistic](Probabilistic/README.md)** | Randomised classes, amplification | Definitions and amplification bricks stand; the named inclusions are proved only through the loose model |
| 9 | **[Space](Space/README.md)** | Space classes, Savitch scaffolding | The abstract reachability core of Savitch's argument is genuine; the named space theorems are proved only through the loose model |
| 10 | **[ZFC](ZFC/README.md)** | Independence scaffolding | Definitions and elementary bricks; every independence certificate is quarantined |
| 11 | **[ZProtocol](ZProtocol/README.md)** | The honesty vocabulary | OPEN / CERT / CLAIM status definitions and small framework lemmas |

## How the areas connect

`Common` holds the constants (143, 120, 13, 10, the prime p5) that the other areas refer to. `PvsNP` holds the definitions everything else is stated in. `Continuum` and `Computability` hold structural mathematics that does not depend on the loose model at all. `Space`, `Probabilistic`, `Interactive`, and `Approximation` state their classes in the `PvsNP` model, which is why the finding above reaches them. `BSD` is a guest: one arithmetic module shared with the BSD programme. `ZFC` is scaffolding for independence questions. `ZProtocol` is the vocabulary the project uses to label its own claims — OPEN (not known), CERT (machine-checked), CLAIM (asserted but not machine-checked).

## What the filing record takes from this library

Exactly this, and nothing more:

- The conditional core: `pnp_clay_combinator` at [propext], with its companion `PeqNP_implies_SAT_in_P` at [propext].
- The structural list: `shannon_counting_argument`, `savitch_squaring`, `LFP_minimal`, `exists_language_escaping_enumeration`, `Cert_PH_UpwardClosed`, `PHDelta_self_complement_succ`, `konig_summary`, `Cert_GCH_Beth_Aleph`, `minPolyK_Q_irreducible`, `E143_discriminant`, `conductor_phi_link` — each trio-only, each printed in the presentation.
- Three facts about the definitions themselves — `P_subset_NP`, `InP_comp`, `PneNP_iff` — cited only with the model finding attached.
- The finding itself: `InP_universal` and `InNP_universal`.

Everything else in this folder is scaffolding, study material, or background — present in the repo, described honestly in its own README, and not cited in the filing.

## Citation

```bibtex
@software{fox_2026_pvsnp,
  author = {Fox, David},
  title = {P versus NP — A Conditional Core, a Model Finding, an Open Study},
  year = {2026},
  version = {p1-exposition-2026-12-01-v2},
  doi = {10.5281/zenodo.24734681}
}
```
