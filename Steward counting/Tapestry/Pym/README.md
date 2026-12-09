# Tapestry — Pym

## What lives here
- PIN-INDEX-FULL-2026-12-08.tsv — the whole-of-scripture pin index: 37,376 verses with (letter-count, total) pairs; SHA-256 f465b38e29e066ac93f8962f763c9837de04e0dda6048d5aed46fd560e031f7e
- Pym is the name David gave this index — Tapestry Pym pin itself

## How it was built
- Counted from the frozen corpora under VALUE-TABLES v1; corpus split: NT 7,927, Tanakh 23,213, Quran 6,236
- Every generated proof in this repo two-way verifies against this file and aborts on mismatch

## How to verify
- `sha256sum PIN-INDEX-FULL-2026-12-08.tsv` must equal the SHA above; 37,376 data rows
- If the hash differs, stop — the index you hold is not Pym
- Path + hash is single source of truth. If a hash differs, stop and report.

## What it does not do
- Pym is an index of counts, not a text — the texts are in ../../Corpus/Editions/

## Board for this folder
- Pym stands as banked 2026-12-08; no row has been edited since
