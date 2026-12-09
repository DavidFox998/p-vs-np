# The Tapestry

Every verse of the three frozen corpora, in-kernel.

Each verse is entered as its word list in a Lean
definition, with a pair theorem —

```
theorem v{part}_{n}_pair :
  verseCount .{house} v{part}_{n} = {letters} ∧
  verseTotal .{house} v{part}_{n} = {total} := ⟨rfl, rfl⟩
```

— recomputed by the kernel to Pym's (letters, total) pair.
Pym is the whole-of-scripture pin index in `Pym/`
(37,376 verses; SHA-256
`f465b38e29e066ac93f8962f763c9837de04e0dda6048d5aed46fd560e031f7e`).
Generation two-way verified every verse against the
frozen text and Pym before any file was written; the
kernel's acceptance is the second, independent count.

## Contents

- `Pym/` — the pin index (PIN-INDEX-FULL-2026-12-08.tsv).
- `PairTheorems/` — 237 Lean files (books split into
  parts of at most 400 verses), 37,376 pair theorems.
- `Errors/` — the failure log, closed: eight Quran files
  OOM-killed in the first build run, diagnosed, and
  handled individually.
- `Finals/` — the Tapestry record, the per-file build
  results, and the gate reports.

## Gate (2026-12-09, Lean 4.12.0)

- 237 of 237 files build exit 0.
- Pair theorems counted two ways at exactly 37,376
  (grep over the files; the manifest's verse sum).
- Sorry census 0; file-declared axioms 0.
- Spot-checked pairs depend on no axioms at all:
  Matthew 1:1, Genesis 1:1, Quran 73:20, Quran 2:282.

## The long verses

Verses over 200 letters (65 of them) are defined word by
word — each word its own definition, the verse the list
of its words by reference. The measured reason is in
`Errors/`: a few hundred letter-constructors in a single
definition run the elaborator's memory away, while the
same verse in word-decomposed form builds in seconds.
The verse remains one verse; its text and its pair
theorem are unchanged.
