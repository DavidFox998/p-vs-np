# ENUMERATION — Target1b over Pym — EXECUTED 2026-12-08

Execution word: David's FIRE (2026-12-08 ~20:27 PST), footing Romans 9:28.
Declaration: DECLARATION-TARGET1B-CORPUS-ENUMERATION-PYM-2026-12-08.md
(banked 2026-12-08 ~20:26 PST on David's word; banked-copy SHA-256
ed69f63d8c019c938a2439bb6f93b58514ccaf3ba10a8c67bdaed1577aeb6bde).
Pin index: Pym = PIN-INDEX-FULL-2026-12-08.tsv, SHA-256
f465b38e29e066ac93f8962f763c9837de04e0dda6048d5aed46fd560e031f7e
(37,376 entries: nt 7,927 · tanakh 23,213 · quran-simple 6,236).

## Method, as declared
Streams imported from the frozen corpus TSVs (MorphGNT SBLGNT NT,
morphhb Tanakh, delivered Quran text; VALUE-TABLES v1 frozen
2026-11-27). Per verse, BEFORE counting, two-way verification:
stream length = Pym letters = TSV letter_count, and
stream sum = Pym total = TSV std_total. A verse failing either
check is not counted. Fold: count = stream length, sum = stream
fold (+). No hand-entered pairs anywhere in the run.

## Results — two independent implementations, exact agreement
Implementation A: enumerate_target1b.py (Python fold over streams,
joined against Pym per verse).
Implementation B: awk fold over the same frozen TSVs (independent
parsing and summation), plus a column tally over Pym itself.

- Verses streamed: 37,376 / 37,376 — no gaps, no duplicates,
  no Pym entry without a stream, no stream without a Pym entry.
- Two-way verification failures: 0.
- count = 191: exactly 3 —
  Revelation 6:8 (nt, sum 21,549) · Quran 4:176 (sum 15,540) ·
  Quran 57:27 (sum 13,713). Identical to the declared three,
  sums included.
- sum = 191: exactly 0.

## Verdict
PASS — the declared claim holds exactly, falsifier live throughout
and not triggered in any of its four clauses.

## Status after this record
The pin's measurement is executed and banked here. The Lean kernel
proof (StewardCounting_Target1b_PROOF.lean, corpus generated from
these same streams through the folds, two-way verified against Pym
during generation) is built separately; the board moves Target1b
to PROVED only when that build is green, axioms clean, sorry 0 —
per the order set when the declaration banked.

## Addendum — proof completion (2026-12-08 ~21:13 PST)
The build is green. StewardCounting_Target1b_PROOF.lean, SHA-256
26665ab7803d7f9c1e7b5bb4c522f3668ca062241c94b1379536eb67094f6d2c,
on pinned Lean 4.12.0: build exit 0; sorry census 0; axiom
declarations 0; #print axioms — target1b_proved [propext,
Quot.sound], count191_exact [propext], sum191_none [propext],
corpus_no191 [propext, Quot.sound] — all inside the classical
trio. The exact-claim theorems also stand in the kernel:
count191_exact (the filter for count = 191 is exactly the three
declared verses, in corpus order) and sum191_none (the filter for
sum = 191 is empty). Architecture, every choice measured: 73
abbrev chunks of 512 verses (explicit Verse.mk literals), grouped
two levels — 8 groups of at most 10 chunks, corpus = the groups —
because a single append chain hits kernel deep recursion
(bisection: 20 appends pass, 40 fail); combinations by rw over the
append lemmas; witness membership peeled from the right end of
the left-nested append chains. Target1b: PROVED. Theorems 1–2c
stand closed as a set.
