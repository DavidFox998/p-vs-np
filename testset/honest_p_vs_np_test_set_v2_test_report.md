# Honest P vs NP Test Set — V2 Test Report (T1–T4 Baselines + Scaling n=11,12,16,22)

**Date:** 2026-12-05
**Test set:** v1 (JSON/CSV banked at ~/workspace/testset/), v2 errata (prose patch only)
**Scope:** Baselines measured on the test set. No proof claim. This report measures algorithms on this family, not P vs NP in general.

---

## 1. What was run

- **T1 Decide:** Is x sphenic? Baseline: trial division.
- **T2 Factor:** Give 3 primes. Baseline: trial division.
- **T3 Route:** Find b with Hamming<=2 AND (a|b) sphenic. Baselines: random-first, hub-first.
- **T4 OR-closure:** List all b with (a|b) sphenic. Baseline: brute-force enumeration.
- **Scaling:** n=11,12 exact (full enumeration). n=16,22 sampled (300-item sample, Hamming via exact flip enumeration, OR via 2000-partner sample, T3 via exact Hamming neighbours).

## 2. Baselines — exact (n=11,12)

| n | Positives | T1 accuracy | T1 mean divisions | T2 success | T3 random mean tries | T3 hub mean tries | T3 fail |
|---|-----------|-------------|-------------------|------------|----------------------|-------------------|---------|
| 11 | 168 | 336/336 = 100% | 10.4 | 168/168 = 100% | 22.2 | 21.9 | 0% |
| 12 | 377 | 754/754 = 100% | 13.1 | 377/377 = 100% | 41.0 | 40.8 | 0% |

Trial division always wins at 11–12 bits. Expected — these widths are tiny. The test set does not claim trial division fails here. It claims: measure how cost grows with n.

## 3. T3 discriminates hubs / leaves / control (n=11, exact)

Valid T3 partners (Hamming<=2 AND OR sphenic):

- 1030 (pop3 hub): 15
- 1034 (pop3 hub): 15
- 1090 (pop3 hub): 11
- 1426 (pop5 leaf): 12
- 1419 (pop6 leaf): 6
- 1281 (pop3 control): 1 — only 1353

Hub triple routes ~2x better than 1419. 1281 is the hardest item in the set. The set separates hubs from leaves on T3 — that is what it is for.

## 4. Finding: OR-hub != T3-hub

Hub-first barely beat random-first (21.9 vs 22.2 at n=11, 40.8 vs 41.0 at n=12).

Top OR-partner hubs at n=11 are 1886 (116), 1630 (106), 1878 (101) — NOT the 1030 triple.
1030/1034/1090 are the top popcount-3 hubs, not the global OR hubs.

OR-hubness does not guarantee T3-hubness. T3 needs Hamming<=2 AND OR sphenic. A global OR-hub can be far in Hamming, so it does not help T3.
Sharper definition: **T3-hub = close + high-OR.** OR-hub alone is not enough.

## 5. Scaling — n=11,12,16,22

| n | Count | Density | Mean Hamming<=2 | Mean OR-partners | Mean T3 valid | Est T3 random tries |
|---|-------|---------|------------------|------------------|---------------|---------------------|
| 11 | 168 | 0.164 | 12.21 (exact) | 52.29 (exact) | — | 22.2 (measured) |
| 12 | 377 | 0.184 | 15.73 (exact) | 102.41 (exact) | — | 41.0 (measured) |
| 16 | 6,612 | 0.202 | 30.79 (sampled) | ~1,821 (sampled) | 20.63 | ~320 (est) |
| 22 | 438,296 | 0.209 | 61.63 (sampled) | ~115,861 (sampled) | 40.96 | ~10,700 (est) |

Method for n=16,22: 300-item random sample. Hamming via exact flip enumeration (all 1- and 2-flip neighbours checked against full sphenic set — exact per sampled item). OR via 2000-partner random sample, scaled to full count. T3 via exact Hamming neighbours then OR test. T3 tries estimated as N / mean_T3_valid.

Reading the curve:

- Density: 0.164 -> 0.184 -> 0.202 -> 0.209. Flattening. Sphenic density does NOT collapse with n in this range.
- Mean Hamming<=2 neighbours: 12.21 -> 15.73 -> 30.79 -> 61.63. Grows roughly like n^2 / something — more neighbours as width grows, as expected (more flip positions).
- Mean T3 valid partners: ~20 at n=16, ~41 at n=22. Grows with n, but slowly.
- Est T3 random tries: 22 -> 41 -> 320 -> 10,700. Grows MUCH faster than T3 valid partners, because N grows exponentially (168 -> 377 -> 6,612 -> 438,296) while valid partners grow linearly-ish (20 -> 41).

That is the honest scaling signal: **random routing gets exponentially harder with n, because the haystack (N) grows exponentially while the needles (valid T3 partners per item) grow only linearly.**

This is NOT a proof of P != NP. It is a measurement on this family: random-first routing scales badly. The open question the test set poses: does a SMART routing strategy (hub-first with true T3-hubs, not just OR-hubs) beat random-first by enough to keep T3 tries polynomial in n? Hub-first as implemented did NOT beat random-first. A better hub definition might. That is the next experiment, not a conclusion.

## 6. T4 — open

Brute force: N checks per item (168 at n=11, 438,296 at n=22). Recall 100% by construction.
Baseline to beat: sublinear. Nobody beats brute force yet.

## 7. What to bank

- v1 data: unchanged, audited, banked.
- v2 errata: prose denominator correction, banked.
- This report: v2 test report — baselines + scaling + OR-hub != T3-hub finding.
- Next experiment (not a conclusion): define a true T3-hub (close + high-OR) and test whether hub-first with THAT definition beats random-first at n=16,22. If it does not, random routing scaling stands as measured.

---

*Built to be measured. Measured true — including the places where the first guess was wrong.*
