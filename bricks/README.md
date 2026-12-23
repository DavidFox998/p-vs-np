# Bricks — the T3 / Kolel brick series

Five standalone Lean files, built one on the next: each brick carries the bricks before it verbatim as its foundation and adds its own corrected statements on top. The subject is the T3 routing question from the honest P vs NP test set (see `../testset/`): partners of a sphenic number at Hamming distance ≤ 2, and the Kolel neighbour rule (the neighbour of `n` is `n + 1` or `n − 1`).

The series' method is measurement first: a statement that measurement refutes is recorded as dead in the next brick's header and appears nowhere as a theorem. The census counts quoted in the headers are **cited from measured tables, not proved as Lean theorems** (the verified-enumerator wall, named in the headers themselves). The measurement tables and verdict notes the headers cite (the Kolel measurement table, `MEASUREMENT-VERDICT.md` files, `KOLEL-PAPER-ERRATUM.md`) are not in this folder in this working tree; the headers are their record here.

## What's in it

- `Brick1.lean` — T3 routing via flip-enumeration is O(n²) on the sphenic family: flip-enumeration lists all Hamming ≤ 2 neighbours in n(n+1)/2 checks, so a T3 partner is found iff one exists among them. The one measured positive from the test set, made into a theorem. Per its header, it proves nothing about P vs NP in either direction.
- `Brick2.lean` — the Kolel twist rule, corrected. The Hamming rules hold (`hamming n (n+1) = trailingOnes n + 1`, and the mirror for `n − 1`); the OR rule as originally written is false (53,760 of 71,680 measured pairs) and is not proved here; the corrected rule — restoration ⟺ twist length `t = run + 1` equals 1 — is what this brick proves.
- `Brick3.lean` — the sub-mask theorem and the exact Kolel slice. Carries Bricks 1–2 verbatim (namespaces `T3Brick`, `KolelBrick`) and proves the corrected Brick 3 statements in `Brick3`. The dead join theorem ("every false partner under OR-only is a Kolel neighbour") was refuted by measurement — the general error is the sub-mask error; Kolel is its loudest slice — and appears nowhere.
- `Brick4.lean` — swap is the only OR-making class; benign Kolel. Carries Bricks 1–3 verbatim; proves the corrected Brick 4 statements. The dead `orMaking_noKolel` statement was refuted by measurement (benign Kolel neighbours are OR-making false partners) and appears nowhere.
- `Brick5.lean` — the true partner census: true partners are exactly the flip neighbours passing both sphenic checks — true = flip minus false. Carries Bricks 1–4 verbatim and adds `Brick5`. With this brick the false side (Bricks 3–4) and the true side are both characterized.

## Gate state

Pin Lean / Mathlib v4.12.0, `testBit` foundation throughout. The files' sorry, `native_decide`, and axiom-declaration counts are each zero (counted on this tree). Bricks 3–5 record in their headers the SHA-256 of each foundation they carry, marked VERIFIED; the chain of custody is in the headers, brick by brick.

## The Superbric — quarantined

A sixth file is associated with this folder in the programme record: the John Superbric, `superbric_john_6_21_41_OPTION_B.lean`, placed in `bricks/` on the remote (2026-12-11). It is **quarantined material** (David's ruling, 2026-12-22): kept verbatim, excluded from the build's claims, and never cited as a result — its contents are not results of this programme and are not described as such here. It is not present in this working tree; this folder on disk holds Brick 1–5 only.

## The path

The bricks stand on the test set in `../testset/` — Brick 1 is that set's one measured positive turned into a theorem, and Bricks 2–5 work the same family's neighbour structure. They are a side lane of the P vs NP programme: exact, small, and closed at Brick 5's characterization. Nothing downstream in the repository builds on them, and they carry no separation claim in either direction.
