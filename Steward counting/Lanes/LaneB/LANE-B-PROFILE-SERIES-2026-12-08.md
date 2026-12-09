# LANE B — the Profile Series — BUILT AND PROVED 2026-12-08

Built on David's FIRE for Lane B in the Steward count room.
Thirteen integers, one file each, Theorem 4's shape: each
integer read at Letter level (per house: attainment by
witness letter, or refusal by exhaustion), at Word level
(attainment witnesses; censuses measured and carried in the
file headers as record, not kernel claims), and at Verse
level over the generated corpus (count filter and sum filter
return exactly the verses Pym carries at that integer, in
corpus order). Generator: gen_laneB_profiles.py; corpus
two-way verified against Pym during generation.

## Gate (pinned Lean 4.12.0)
- All 13 builds exit 0 (76–89 s each). Profile_21 rebuilt
  exit 0 after the correction below.
- Sorry census 0 and axiom declarations 0 in all 13 files.
- #print axioms spot checks (profile_21, profile_60,
  profile_419, profile_1419): each depends on [propext]
  only — inside the classical trio.

## The thirteen profiles (occ = word occurrences G/H/A;
## count-set / sum-set = verses of Pym at that integer)
- 21 — letter: none. words: 2 / 616 / 50. verses: 258 / 0.
- 60 — letter: all three houses. words: 16 / 1262 / 134. verses: 442 / 0.
- 93 — letter: none. words: 163 / 383 / 157. verses: 209 / 0.
- 131 — letter: none. words: 100 / 298 / 724. verses: 35 / 0.
- 203 — letter: none. words: 21 / 137 / 14. verses: 2 / 0.
- 223 — letter: none. words: 148 / 133 / 60. verses: 1 / 0.
- 226 — letter: none. words: 12 / 499 / 108. verses: 0 / 0.
- 353 — letter: none. words: 46 / 243 / 7. verses: 0 / 0.
- 419 — letter: none. words: 67 / 165 / 29. verses: 0 / 1
  (Quran 37:94, count 16, total 419 — the sum-set's one verse).
- 569 — letter: none. words: 127 / 17 / 12. verses: 0 / 0.
- 1000 — letter: Arabic only. words: 765 / 31 / 17. verses: 0 / 7.
- 1389 — letter: none. words: 4 / 0 / 0. verses: 0 / 3.
- 1419 — letter: none. words: 44 / 0 / 0. verses: 0 / 8.

## Files (SHA-256)
- Profile_21: b11ff0763bbdcf222266d4c202fb69ea62b5968c09e5596193cb850a2a8a53ba
- Profile_60: 5e0380d340fb15885ea85dc420f4b94e1a4ba1a847e483550f48f67a94373053
- Profile_93: 9a44325a8171f8e742e57b8ddf7dffd4e0a22bf37ceaf315a1eb4d90a5e23f27
- Profile_131: 295968846a25b42d1bb6668c9f70c3e3dec2aeae23c3ee3c17ffc3b098ad31ed
- Profile_203: e9b015db9788822b50b9900d606c7a2132453fddf875f7b99fe233d10a356ac3
- Profile_223: ffef82d65676543aaa39c89a6f75dbb0b77b87ecf657b5dba80a0195abd05442
- Profile_226: c082b8602a6dfac59276c1e554fdac6f68525ddfa4058a94247b186f13c65250
- Profile_353: 35d6c0a26362ec4a79f41e077db68263b186c5ea2cafe13163703ec66633c8b2
- Profile_419: 83fbfc961f52efc632bb7c7367f4186a1d66b03a9e95f0eeb9fba164437d1215
- Profile_569: c0244a9455ffda8780b0745bb577f9c80782a6dc82703667e84db2b1a8bfe78a
- Profile_1000: c0fbf27e9d4dc9e07047eea3ee29ae5ede8cf403580233701fc2b43bdbd20f68
- Profile_1389: 91d72351aaaf89aa51d27bc381a8a05cda6ee43a690e8e6feea09ba336c4b75c
- Profile_1419: 02e24f1bd56ceeaaf8d3e57295de2954c061cc0be273067d34f67daa2faf7cac

## Correction carried (David's word, 2026-12-08 22:39 PST)
The study measures the text; it is not a personal journey,
and the map is not made through observation of David. The
generator's داوود witness note was rewritten in textual
language ("the Arabic half of Theorem 3's non-meeting pin:
Δαυίδ 419 ≠ داوود 21") in both the generator and
Profile_21, and Profile_21 was rebuilt green (hash above is
post-fix). All named witnesses are stated as facts of the
text: ἐλεγμόν at 2 Timothy 3:16, θεόπνευστος at its one
standing, ἀφίημι at John 14:27, داوود at Quran 2:251,
ἀγάπη standing from Matthew 24:12. The lemma form ἐλεγμός
stands nowhere as a form; Profile_353 rests on standing
witnesses (first μήτε, Matthew 5:34), its fold as a form
remaining Theorem 5's.

## Board
Theorems 1–2c closed · Theorem 3 PROVED · Theorem 4
PROVED · Theorem 5 PROVED · Lane A PROVED (180 gates) ·
**Lane B PROVED (13 profiles)**. Open: Lane C (Word Census
in-kernel) and the horizon (full Tapestry) — at David's
word. Virtue map untouched throughout (md5
459c9af1bd1192d2cc99b12dd8f9c12d).
