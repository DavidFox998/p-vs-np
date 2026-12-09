# Corpus

## What lives here
- VALUE-TABLES-v1/ — the frozen value tables (Greek, Hebrew, Arabic), frozen 2026-11-27
- Editions/ — the frozen texts the counts were taken from: nt/ (MorphGNT SBLGNT), tanakh/ (morphhb), quran-simple/ (delivered Quran text)

## How it was built
- Frozen before the counts: the tables and texts in this folder are the inputs every proof in the repo was generated from, banked unchanged
- SHA of VALUE-TABLES.md: 7c0f434fb3d0279af78cf9121970762ac4b8704a2f78b40b7cbd4ee1828a8b89

## How to verify
- Count the editions: 27 NT books, 39 Tanakh books, 114 surahs, each as .tsv (the counted form) beside its .txt
- Any change to a file here forks every pin that cites it — see ../Pinning/ for the STALE rules
- Path + hash is single source of truth. If a hash differs, stop and report.

## What it does not do
- This folder does not interpret the texts — it banks them, frozen, as the study's inputs

## Board for this folder
- Corpus frozen as banked; no file edited since the freeze
