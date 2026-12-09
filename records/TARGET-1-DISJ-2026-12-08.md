# TARGET 1 — pinned 2026-12-08, David Fox's live word
## (this room, 08:38 PST: "Target 1 — pin it and
## hand it to the P vs NP room"). The P vs NP lane's
## standing NO TARGET — HOLD is superseded by this
## pin, on David's word. Execution belongs to the
## P vs NP room; this record is the pin it executes
## against.

## The target

Prove and formalize, trio-only, the deterministic
communication complexity of DISJOINTNESS:

DISJ_n(x, y) = 1 iff x and y, as subsets of [n]
(bitvectors of length n), are disjoint.

Statement (classical theorem; the statement is
already a theorem — that is why it was picked):
D(DISJ_n) = n + 1 under the both-parties-know
convention. Upper bound: Alice sends her set
(n bits); Bob computes and returns the answer
(1 bit). Lower bound: the fooling set
{(a, a-complement) : a in {0,1}^n} has size 2^n,
no two of its pairs share a monochromatic
rectangle, so any deterministic protocol has at
least 2^n leaves — depth at least n — and the
answer bit completes n + 1 under the convention.

CONVENTION CARE POINT (for the definitions step):
the n vs n+1 split is a convention about who must
know the answer at the end. The definitions step
fixes the convention FIRST and states the theorem
in its final form under that convention. No proof
work before the definitions are banked and
signed.

## Why this target (the record of the pick)

Of the three candidates sized on 2026-12-08,
Target 1 is the only one whose statement is
already a proved classical theorem AND closable
with the house's machinery. Target 2 (Baker-Gill
-Solovay formalized) is named the HORIZON this
ladders to — a defined class, a proved barrier —
not the first step: at pin v4.12.0, oracle-machine
infrastructure is near zero and the job is months
of infrastructure before any barrier. Target 3
(the census question, whether min v over Band W
grows without bound) is a CONJECTURE with ten data
points, not a theorem; it is not picked, and it is
not to be called "the census theorem."

The methodological asset from the Two-House
night carries into this lane: define the class
first, prove the barrier second, no general
claims. Target 1 is that discipline applied to a
real separation.

## The honest label (permanent)

Target 1 is a RESTRICTED-MODEL separation:
deterministic communication complexity. It is not
P vs NP, it does not bear on P vs NP directly,
and it is never to be dressed as doing so — in
any write-up, filing, or summary, by any seat.

## Closing criteria (all required)

- Definitions banked and signed by David before
  proof work: deterministic protocol (tree /
  rectangle partition), cost, the DISJ function,
  the output convention, the theorem's final
  statement under that convention.
- Fooling-set lemma proved.
- Both directions proved (upper bound protocol;
  lower bound by the fooling set / rectangles).
- Lean build green at pin v4.12.0; zero sorry;
  zero axioms beyond the classical trio (propext,
  Classical.choice, Quot.sound); census zero —
  the house Axiom-Zero gate, in full.
- Pair mode governs: David authors the
  mathematics; the room does mechanical edits,
  builds, and CI; anything changing hypotheses,
  conclusions, signatures, or proof structure
  gets a before/after diff for his sign-off;
  nothing merges to main without his word.

## First step

Definitions. Not the proof. The room prepares the
definitions and the theorem's final statement for
David's sign-off, then proof work begins.

Pinned. Handed to the P vs NP room 2026-12-08.
