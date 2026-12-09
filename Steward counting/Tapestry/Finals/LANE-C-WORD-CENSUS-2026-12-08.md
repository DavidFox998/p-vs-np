# Lane C, wave 1 — the Word Census in-kernel (2026-12-08)

Built on David's word in the Steward count room ("Lets start
Lane C in house," 2026-12-08 ~23:05 PST), after the relay
update he ordered first. Generator:
`gen_laneC_lean.py`; files in `lean/lanec/` (47 files).

## Declaration (stated in each census file, before execution)

Claim: over each house's word corpus (words as fold values in
corpus order), the occurrence censuses that carry rulings are
exactly the banked measured ones — Greek 191: 65, 301: 903,
1419: 44; Hebrew 191: 228, 301: 377, 1419: 0; Arabic 191: 62,
301: 86, 1419: 0 — as kernel theorems:
`(wordCorpus.filter (· == n)).length = census`.
Falsifier: any count differing fails its theorem's build;
generation aborted unless its own counts matched the bank and
every verse's word folds summed to its frozen total.
Scope: occurrence counts only; distinct-form counts remain
measured record (a value list carries no form identity).

Corpus sizes: Greek 137,554 words / 269 chunks; Hebrew
305,507 / 597; Arabic 78,245 / 153. Total 521,306 words,
two-way verified per verse at generation, zero failures.

## Measured failures, printed

1. First shape — one file per house — was OOM-killed on all
   three houses (exit 137, ~2 minutes in, 6 GB VM). Replaced
   by chunk files of 512 words (24 chunks per file) plus one
   census file per house combining via groups of 10 chunks
   and supergroups of 10 groups.
2. The census files' first build failed instantly: a `/-!`
   module doc comment before the `import` lines is not
   permitted (imports must be the file's first commands).
   Header changed to a plain comment; rebuilt.
3. The Hebrew census (597 chunks) aborted with a stack
   overflow at the default 8 MB stack. Rebuilt under a 1 GB
   stack (`ulimit -s 1048576`): exit 0 in 158.9 s. The Arabic
   and Greek censuses built at the default stack (37.2 s,
   64.6 s).

## Gate — Lane C wave 1 PROVED

- All 47 files build exit 0 on the pinned Lean 4.12.0
  (44 chunk files at ~35 s each; censuses as above).
- Sorry census 0; file-declared axioms 0.
- `#print axioms` on all nine census theorems
  (`census_191`, `census_301`, `census_1419` × three houses):
  each depends on **[propext] only** — inside the classical
  trio, nothing else.

Census file SHA-256:
- ArabicCensus.lean `bd4160d34e34576a7c6988e7bdc60f63b1bd679e82d9009aed2d0683cd75835f`
- GreekCensus.lean `c975fdfe0bdd259790ea606b94b9c4beed4e49f05dec9eac7c46ed19722dcedd`
- HebrewCensus.lean `7b99b2d4cbf803cb74459851a21edfdb7139fa2fb4b6f7281f6509d8403f4d22`
- All 47 files' sha256sum listing, hashed: `90809de6b0c04a7adaa74de672bf7e5c4e93aa35c99cd4daab155aaec62d7374`

## What this closes

The word-level halves of the 191, 301, and 1419 profiles now
stand in-kernel: 191 ordinary at word level in every house
(65 / 228 / 62), 301 likewise (903 / 377 / 86), and 1419
Greek-only at word level (44 / 0 / 0) — the last now a kernel
fact, not only a measured one. Wave 2 (the thirteen Lane B
integers' word censuses on the same machinery) is not fired;
it awaits David's word.
