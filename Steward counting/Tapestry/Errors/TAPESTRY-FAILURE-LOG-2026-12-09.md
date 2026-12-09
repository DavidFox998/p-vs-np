# Tapestry failure log — the eight killed files (2026-12-09)

David's word (2026-12-09 07:39 PST): "Make a list — keep a
log of those failures and fix for theological and
mathematical reasons. They may have to be handled
individually."

Handling rule, per that word: each file is handled
individually. A fix may change only the elaboration
mechanics — never the text, never the statement. The verse
stays whole (it is the given unit of the text; it is not cut
to fit the elaborator), and every pair theorem keeps its
exact statement and folds (the claim is not weakened to fit
the machine).

## The list — main run on the Vast box, all exit 137 (killed)

| File | Verses | Killed at | Longest verses (letters, total) |
|---|---|---|---|
| Tapestry_Quran_002_p1.lean | 286 | 440 s | 2:282 (551, 39227); 2:102 (308, 18514); 2:196 (290, 20617); 2:233 (288, 21290) |
| Tapestry_Quran_003_p1.lean | 200 | 614 s | 3:154 (291, 20591); 3:7 (197, 16344) |
| Tapestry_Quran_004_p1.lean | 176 | 499 s | 4:12 (299, 18892); 4:102 (281, 25306); 4:11 (271, 16321); 4:23 (265, 22484) |
| Tapestry_Quran_005_p1.lean | 120 | 412 s | 5:6 (281, 16070); 5:41 (281, 22308); 5:110 (280, 25584); 5:3 (278, 25362) |
| Tapestry_Quran_022_p1.lean | 78 | 664 s | 22:5 (262, 24428); 22:78 (199, 8048) |
| Tapestry_Quran_024_p1.lean | 64 | 1146 s | 24:31 (350, 25614); 24:61 (315, 22085) |
| Tapestry_Quran_033_p1.lean | 73 | 798 s | 33:53 (294, 23481); 33:50 (267, 15967) |
| Tapestry_Quran_073_p1.lean | 20 | 2048 s | 73:20 (329, 29663); next longest 51 |

The other 229 files built green (exit 0), including every
NT and Tanakh file. All eight failures are Quran files;
every one holds at least one verse of 262+ letters, and
073 is the pure case: one long verse (329) in a 20-verse
file whose other verses are ≤ 51 letters.

## Diagnosis, measured in order (2026-12-09)

1. **Parallel-contention hypothesis — DISPROVED.** First
   read: 24 parallel builds sharing the container's
   151 GiB cgroup cap killed the largest residents. But a
   solo rerun of 073 (14 KB file) on the idle box grew
   ~5.8 GB/min without bound and had to be killed by hand.
2. **Single-verse repro (local).** Frame + verse 73:20 +
   its pair theorem: explodes past 4 GB in ~69 s.
3. **Not the proof word.** The same repro with `by decide`
   in place of `⟨rfl, rfl⟩` explodes identically.
4. **Not the theorems.** Frame + the verse definition
   alone, no theorem at all: explodes past 3 GB in ~51 s.
   The fault is in elaborating the verse definition
   itself.
5. **Not the frame.** The frame alone (header, options,
   all shared definitions): exit 0 in 2 s, 174 MB peak.
6. **Not the content.** A synthetic verse with 73:20's
   exact word-length profile but every letter `.Alif`
   explodes the same way; so does one flat word of 329
   `.Alif`. Pure shape: a ~329-element nested list literal
   of Arabic letters runs the elaborator's memory away.
   (Contrast tests — direct `List` types vs `VerseOf`,
   Greek letters, Nat literals — running to pin the exact
   trigger; results appended when they land.)
7. **Contrast tests (same morning) — trigger pinned.**
   A 329-element list of `.Alif` under the direct type
   `List LetterArabic` explodes; nested under
   `List (List LetterArabic)` explodes; 329 `.Alpha` under
   `VerseOf .Greek` explodes; 329 Nat literals under
   `List Nat` build in 2 s at 174 MB. The trigger is the
   element kind, not the house, not `VerseOf`, not the
   frame: **a few hundred constructor literals in one
   definition run the elaborator's memory away**, roughly
   superlinearly — shorter verses pass but slowly
   (Revelation's file, verses ≤ 269 letters, took 526 s).

## Fix — verified on the pure case

Word-level decomposition of the long verse definitions:
each word of the verse becomes its own small definition,
and the verse definition is the list of its words by
reference. The verse remains one verse, its text and its
pair theorem unchanged; only the elaborator's path to the
same term changes.

Verified on 73:20 (2026-12-09): the decomposed definition
plus the unchanged pair theorem `⟨rfl, rfl⟩` builds at
**exit 0 in 2 s, 174 MB peak** — against unbounded growth
for the monolithic form. Rule adopted for regeneration:
every verse over 200 letters is word-decomposed, in all
files, one uniform rule; statements and theorem names are
untouched. The eight files are then rebuilt and gated
individually, per David's word.

## Status — CLOSED 2026-12-09

- All eight files FIXED by the word-decomposition rule
  and rebuilt green individually in the final full run:
  002 (174 s), 003 (82 s), 004 (113 s), 005 (76 s),
  022 (28 s), 024 (41 s), 033 (27 s), 073 (4 s).
  Their 1,017 verses are in kernel; the Tapestry stands
  complete at 237/237 files, 37,376 pair theorems —
  record: `TAPESTRY-2026-12-09.md`.
- The Vast box (64890765) was destroyed after the gate,
  destruction verified; spend ≈ $1.01.
