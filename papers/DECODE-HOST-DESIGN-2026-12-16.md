# DECODE HOST (5j(iii)) — design note, layout contract, stage decomposition
Written 2026-12-16 by the decode-host run (fired order: decode host next
after the capstone banked 2026-12-16). Base re-verified before design:
module 2,421,115 bytes, SHA-256 0ba67c79…, 1,063 theorems (raw grep and
comment-stripped grep agree), sorry 0 / native_decide 0 both ways, frozen
files byte-identical locally and on the box (bench id and endpoint redacted for publication; design content unchanged).

## What the host must compute

`decCfgL n` (5d, banked) unfolds as a fixed tree of `Nat.unpair` splits:

```
(E, R)  = Nat.unpair n              -- E = encBits env, R = pair (encModeL mode) (encStackL stack)
(M, S)  = Nat.unpair R              -- M = encModeL mode, S = encStackL stack
(L, V)  = Nat.unpair E              -- env = bitsOfLen V L        (decBits)
(tm, p) = Nat.unpair M              -- mode: tm = 0 → eval p; tm = 1 → ret (decBool p); else FAIL
(k, B)  = Nat.unpair S              -- stack: k frames in body B  (decStackL)
per frame (decStackBody, k times):
  (fc, B') = Nat.unpair B           -- fc = frame code
  (tf, q)  = Nat.unpair fc          -- frame tag shells (decFrameL):
                                    --   tf=0 kAndL q; tf=1 kOrL q; tf=2 kNot;
                                    --   tf=3/4: (i, q1) = unpair q; (m, q2) = unpair q1;
                                    --           (eb, tb) = unpair q2;
                                    --           σ = decBits eb (itself an unpair: (len, val));
                                    --           tried = decBool tb
                                    --   else FAIL
```

So one full decode = 5 + k·(2 or 5) `unpairBlock` invocations, plus the
bit-list materialization `bitsOfLen V L` (a length-bounded copy of V's
bits — the banked copy machines move values between tracks; the env
list IS the track value read at length L, so no separate materialization
machine is needed if the contract states env by (length, value)).

## Layout contract (stated for the host, in the house style)

The host works in windows of the banked `unpairBlock_run_window` form:
window size `12ℓ + 12`, four ruler-railed triple streams (A, B, C, D) of
uniform width ℓ per window. A decode of a code `n < 2^ℓ` (with
`2·√n + 2 < 2^ℓ`) consumes ONE window per unpair split, the split's
input code preloaded on the window's stream A (track 1 = code,
track 2 = 1, per `SqrtInv · ℓ n 1 0`), streams C and D zero, and leaves
`(fst, snd) = Nat.unpair code` on the window's stream C tracks 1/2,
done state 1490 at the C head, stable forever.

The decode host's own contract (the statement the full run
characterization must prove): given a master region holding the
configuration code `n` on its first window's A stream and enough
consecutive clean windows (5 + 5k for a k-frame stack, each satisfying
the window entry invariant), the host halts in a stable done state with
the decoded components on contract tracks: env as (length L on one
track, value V on another) of window 3, mode tag and payload from
window 4, stack count and body head from window 5, and each frame's
(tag, fields) in its own window group — i.e. exactly the data
`decCfgL n = some ⟨env, mode, stack⟩` unfolds to, or a stable FAIL
park when a mode/frame tag is out of range (decCfgL = none).

## The named gap (why the full host is not one gated piece today)

`unpairBlock_run_window` preserves reads only at/after the window's
end and only off the window's A track-1 line, and its record states
verbatim that "a simultaneous multi-window composition is *not*
claimed here". Sequencing window j+1 after window j therefore needs a
new lemma the banked state does not contain: from window j's exit
`UState` package, re-establish window (j+1)'s full entry invariant
(`SqrtInv` preload for the next split's code — whose value sits on
window j's C tracks, a different window — plus C/D-zero and guard
facts), i.e. a cross-window transport + a code move between windows.
That transport, the FAIL-branch routing on mode/frame tags, and the
frame-count iteration are the remaining build, on the scale of the
capstone's own segment chain (17 segments). Per the fire's terms, no
partial characterization is banked: this run closes the first chained
segment (the reusable core, below) in dev and leaves the rest named.

## Stage decomposition (in order)

- **DecCtx (this run, dev):** `unpairCore` — `unpairBlock` with its
  three sink self-loop pairs (states 1490/1491/1492, exactly 2 entries
  each) dropped, on the `sqrtCore`/`xcopyCore` pattern — plus
  `tableSucc_unpairCore` / `stepDet_unpairCore` / `runDet_unpairCore`
  transfers: a core run agrees with the whole block's run while the
  block's run has not reached a sink. This is the embedding unit every
  decode stage consumes (a shifted copy per window, glue owning exits).
- **DecStage1:** one host embedding `unpairCore` once at a fresh
  offset with glue to a host done state; Det + run characterization =
  the outer split (E, R) = unpair n on stream C. (First bankable
  stage machine.)
- **DecStage2:** cross-window transport lemma + second/third windows:
  (M, S) = unpair R and (L, V) = unpair E, components on contract
  tracks.
- **DecStage3:** mode shell dispatch with FAIL park (tag ∉ {0,1}).
- **DecStage4:** stack shell (k, B) + counted frame iteration with
  per-frame tag dispatch and FAIL park — the iterated part proper.
- **Decode host capstone:** composition of stages 1–4 under the
  contract above; Det; full run characterization (some and none
  cases); stable done state. Then the module header moves to
  "decode host BANKED; encode host next".

## Gate form
Chained-olean, per David's 2026-12-16 ruling: segments against the
banked oleans (base `WorldsEvaluator` 715-theorem olean `2d2bc983…`
plus the capstone Seg oleans), every segment EXIT=0, then a #print
axioms audit over the full chained environment. No monolith build.
