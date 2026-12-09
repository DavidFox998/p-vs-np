# LANE A — the Gate of Every Book — BUILT AND PROVED 2026-12-08

Built on David's word in the Steward count room (2026-12-08
~22:13 PST, Lane A of the proving-ground lanes). Placement
by rule, no choosing: the first verse of every book in the
frozen corpora, entered as its word list and recomputed
in-kernel — a proved verse standing at the gate of every
book of all three houses.

File: lean/StewardCounting_LaneA_Gates.lean
SHA-256 afd0501eca298850b5f7e5090f3351143c7edf70bcacf198497fa82eecd2c92b
Generator: gen_laneA_lean.py — verses GENERATED from the
frozen `letters` text, never hand-entered; per-verse two-way
verification during generation (mapped letters = frozen
letter_count, fold = frozen std_total, cross-checked against
Pym) with abort on any mismatch; marks and elision signs
skipped as non-letters per VALUE-TABLES v1, every skip judged
by the two-way check.

## Gate (pinned Lean 4.12.0)
- Build exit 0 (36 s). Sorry census 0. Axiom declarations 0.
- #print axioms spot checks across all three houses and the
  coverage theorems (gate_nt_001_pair, gate_tanakh_001_pair,
  gate_quran_001_pair, gate_quran_114_pair, gates_nt_count,
  gates_tanakh_count, gates_quran_count): each "does not
  depend on any axioms."

## What stands proved
180 gate theorems, one per book: verseCount and verseTotal
through the folds return Pym's pair exactly, by rfl —
27 NT gates, 39 Tanakh gates, 114 surah gates (coverage
itself proved: gates_*_count, lengths 27 / 39 / 114 by rfl).
For the surahs the first row follows the source's own
convention as frozen (Bismillah as delivered; surah 1's gate
is the Bismillah itself, 19 letters, 786).

First gates, for the feel of the weave: Matthew 1:1
(45, 6274) · Genesis 1:1 (28, 2701) · Al-Fatiha 1:1
(19, 786) · An-Nas 114:1, the last gate (33, 2039) — pairs
as carried in the file's doc comments, each one
kernel-checked. (The last pair was first written from
memory as (25, 841) and corrected against the file the same
night — the file, not memory, is the source.)

## Board
Theorems 1–2c closed · Theorem 3 (Level framework) PROVED ·
Theorem 4 (301 profile) PROVED · Theorem 5 (2 Timothy 3:16
entry) PROVED · **Lane A (Gate of Every Book) PROVED — 180
gate verses.** Open lanes, at David's word: Lane B (Profile
Series), Lane C (Word Census in-kernel), and the horizon
(full Tapestry, verse by verse on this spine). Virtue map
untouched throughout (md5 459c9af1bd1192d2cc99b12dd8f9c12d).
