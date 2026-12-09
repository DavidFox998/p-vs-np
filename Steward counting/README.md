# Steward counting — inside p-vs-np

This folder is assembled from the canonical repository —
**[DavidFox998/steward-counting](https://github.com/DavidFox998/steward-counting)** —
which is the source of truth. Every file here is a hash-checked copy of
the file at the same relative path there; if a file ever differs between
the two, the hash says so, and the canonical repo governs.

## The tree system

Two homes, one source of truth. The canonical repo is assembled first —
declarations (Pinning), then Corpus, then the Tapestry, then the
Theorems, each step hash-verified after copy — and this folder is
assembled from it, hash-checked, never hand-copied. The `Lanes/` folder
is the one part that lives only here: the gate reports for the
proving-ground lanes run on the Tapestry's frame.

## Two things live in this repository

The p-vs-np repo holds two things, and they are not the same claim:

1. **Steward counting** — an open-source method for counting in Lean as
   theorems, with level-typed facts, pins, and refusals. **No sealed
   kernel.** Theorems 1–5 and the full Tapestry (37,376 verses of the
   Greek NT, Hebrew Tanakh, and Quran in-kernel as pair theorems against
   the pin index Pym) are proved, banked, and verifiable. This folder is
   that frame, mirrored.
2. **The actual Clay problem** — P vs NP itself, in its own lanes
   elsewhere in this repo, under its own gate. **Not landed.** No
   separation theorem is proved; nothing here claims one.

## DOIs — held apart

A DOI is a freeze: you freeze what is finished, not what is still
moving. The two things above DOI **separately**, or not at all:

- Steward counting DOI's on its own, from the canonical repo, when it is
  minted — it says: this frame, these theorems, this Tapestry, proved.
- **The P vs NP DOI is HELD until the Clay side lands.** No DOI is
  minted for p-vs-np now: it would seal an unlanded Clay claim together
  with a finished frame, and no reader could later tell which part was
  proved and which was still open. A DOI does not hold a place — it
  publishes a claim.

## Layout

- `Theorems/` — Theorems 1–5, identical to the canonical repo.
- `Tapestry/` — Pym, the 237 pair-theorem files, Errors, Finals.
- `Pinning/` — declarations, import, adoption, correction.
- `Corpus/` — the frozen value tables and editions.
- `Lanes/` — Lane A (Gate of Every Book), Lane B (Profile Series),
  Lane C (Word Census): gate reports, here only.

## License

Dual-licensed, as in the canonical repo: code under the
Apache License 2.0, data and documents under CC BY 4.0 —
see the LICENSE files in this folder.
