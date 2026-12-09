# Corpus — Editions

## What lives here
- nt/ — MorphGNT SBLGNT, 27 books (.tsv counted form + .txt)
- tanakh/ — morphhb, 39 books (.tsv + .txt)
- quran-simple/ — the delivered Quran text, 114 surahs (.tsv + .txt)

## How it was built
- The .tsv files are the frozen form every generator read: one row per verse, its letter stream the counted object
- Word = one MorphGNT row (Greek); the other houses follow their sources as frozen

## How to verify
- Count: 27 / 39 / 114 files per format; spot-check any verse's stream against ../../Tapestry/Pym/ — length and fold must equal its pair
- These files are inputs: if one differs from the frozen bank, every downstream pin citing it goes STALE
- Path + hash is single source of truth. If a hash differs, stop and report.

## What it does not do
- This folder does not choose between editions — it banks the three the study was counted from

## Board for this folder
- Editions stand frozen as delivered; Pym and the Tapestry were counted from exactly these bytes
