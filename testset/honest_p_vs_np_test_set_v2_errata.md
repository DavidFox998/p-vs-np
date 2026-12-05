# Honest P vs NP Test Set — V2 Errata (Prose Patch Only)

**Version:** v2 errata to v1
**Date:** 2026-12-05
**Scope:** Honesty-section prose ONLY. Data, positives, negatives, OR-partners, Hamming fields UNCHANGED.
**Status:** V1 data survived full brute-force audit with zero mismatches. This errata corrects one denominator error in the prose.

---

## What v1 got wrong

V1 honesty section quoted hit rates using C(11, p) denominators — all 11-bit strings:

- Pop 6: 43/462 = 9.31%, 419 lookalikes — WRONG POPULATION
- Pop 3: 4/165 = 2.42%, 161 lookalikes — WRONG POPULATION

The dataset only contains IN-RANGE numbers 1024–2047, where bit 10 = 1 always.
The correct denominator is C(10, p-1), not C(11, p).

## Corrected figures (in-range, verified)

- Pop 6: C(10,5) = 252 patterns, 43 sphenic → hit rate 17.06%, 209 lookalikes
- Pop 3: C(10,2) = 45 patterns, 4 sphenic → hit rate 8.89%, 41 lookalikes
- Pop 5: C(10,4) = 210 patterns, 35 sphenic → hit rate 16.67%, 175 lookalikes

## What does NOT change

- Positives: 168 at n=11, 377 at n=12 — complete sphenic sets, exact set match, every factor list correct.
- Negatives: all genuinely non-sphenic, popcount distribution matched count-for-count, zero overlap.
- OR-partners: definition (other sphenics b at same width with x|b sphenic) reproduces all 1,090 items with zero mismatches.
- Hamming fields: exact. Means 12.21 (n=11) and 15.73 (n=12) as stated.
- Anchors: hub triple 1030/1034/1090 (Hamming 2s, AND=1026, backbone {1,10}, OR=1038 sphenic, partners 97/95/100),
  1435 sitting Hamming 1 from 1419 and Hamming 2 from 1426, control 1281 at Hamming 4 from all three hub members.
- XOR-partners: 0, as claimed.
- Self-deprecating part: pop-6 mean 47.05 vs 1419's 33, pop-5 mean 55.00 vs 1426's 70. Pair exaggerates the rule. Still true.
- Correlations: popcount vs OR-partners r=-0.162 (weak), popcount vs Hamming<=2 r=-0.030 (none). Unchanged.

## Does the conclusion change?

No — it sharpens it.

Pop 6 still has the higher in-range hit rate (17.06% vs 8.89%) and still has far more lookalikes (209 vs 41).
Density != predictability still holds. Hubness = predictability still holds:
pop-3 hubs route to 95-100 OR-partners, pop-6 leaf 1419 routes to 33.

The routing claim was measured on the set itself, not on the denominator, and is unaffected.

## V1 file references (banked, unchanged)

- honest_p_vs_np_test_set_v1.json — SHA-256: a93d36dd39e6c6fbef7215bb013b32472c449de74f74316f375b8bd1661975cf
- honest_p_vs_np_test_set_v1.csv — SHA-256: a59f8f64e76cd5c5cd31bac6b6e01333c8d5ea96b328fa442c91e49716176e98
- Banked at ~/workspace/testset/ — ready to run in Python or Lean as-is.

## How to use v2

Bank this errata alongside v1. Do NOT re-download or re-issue the data files.
When quoting hit rates / lookalikes, quote the CORRECTED in-range figures above.
When quoting routing / OR-partners / Hamming / anchors, quote v1 — it measured true.

---

*This errata is honest because the set was built to be measured, and it measured true — including the flaw.*
