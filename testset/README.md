# Testset — the honest P vs NP test set

A measured dataset, not an argument. The test set holds the complete sphenic sets at widths 11 and 12 — a sphenic number is a product of exactly three distinct primes — with their factor lists, OR-partners, and Hamming neighbourhood counts, plus matched non-sphenic negatives, so that algorithms for the T1–T4 tasks (decide, factor, route, OR-closure) can be measured against exact ground truth.

Its own scope sentence, which travels with it: **this test set measures algorithms. It does not prove P ≠ NP or P = NP.**

## What's in it

- `honest_p_vs_np_test_set_v1.csv` — the v1 data, 1,090 rows: width, number, binary form, popcount, sphenic flag, factors, OR-partners, Hamming-1 and Hamming-≤2 counts, role (hub / leaf / control), notes.
- `honest_p_vs_np_test_set_v1.json` — the same v1 set in JSON form.
- `honest_p_vs_np_test_set_v2_errata.md` — the v2 errata: a prose-only patch. The v1 data survived a full brute-force audit with zero mismatches; the errata corrects one denominator error in the honesty section's hit rates (the in-range denominators are C(10, p−1), not C(11, p)). Data, positives, negatives, OR-partners, and Hamming fields are unchanged.
- `honest_p_vs_np_test_set_v2_test_report.md` — the v2 test report (2026-12-05): the T1–T4 baselines measured on the set at n = 11, 12 exactly and n = 16, 22 sampled. Positives: 168 sphenic at n = 11, 377 at n = 12, exact set match. Its findings are measurements — trial division wins at these widths; T3 separates hubs from leaves (the control item 1281, with exactly one partner, is the hardest item in the set) — and the report says so at that type.

## The path

This folder is the ground the brick lane stands on: `../bricks/` takes the set's one measured positive — T3 routing via flip-enumeration is O(n²) — and makes it a theorem (Brick 1), and the Kolel bricks work the same family's neighbour structure. The set itself stays what it is: exact data, honestly labelled, with its errata kept beside it rather than folded in silently.
