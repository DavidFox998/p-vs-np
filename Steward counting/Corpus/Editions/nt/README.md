# Corpus — Editions/nt

## What lives here
- 27 .tsv files — the counted form: one row per verse, letter stream per verse
- 27 .txt files — the same text in raw form
- MorphGNT SBLGNT — the Greek New Testament, 27 books

## How it was built
- Frozen as delivered; the generators read the .tsv form and two-way verified every verse against Pym

## How to verify
- Count the files: 27 per format
- Fold any verse's stream under VALUE-TABLES v1: length and sum must equal its Pym pair
- Path + hash is single source of truth. If a hash differs, stop and report.

## What it does not do
- This folder banks the text; it does not argue for the edition

## Board for this folder
- Frozen and standing as the study's input
