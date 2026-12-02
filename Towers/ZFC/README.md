# ZFC — independence scaffolding

Some statements can be neither proved nor disproved from the standard axioms of set theory (ZFC) — the continuum hypothesis is the famous example, shown independent by Gödel (1940) and Cohen (1963). This area was built to hold that kind of question: a small formal scaffolding in which provability itself can be talked about.

Read this README's second half before believing anything in the first: the scaffolding stands, but every independence *result* that was once stated here is quarantined.

## What's in it

- `IndependenceFramework.lean` — the scaffolding: a provability predicate and a model predicate (both opaque placeholders — named, typed, and deliberately without content), small definitions around them (constructible-universe data, independent conjunctions), and elementary bricks.
- `ZFCCollection.lean` — the index file that gathers the area into the library.

## What is proved here

Elementary facts about the scaffolding's own definitions — nothing that depends on giving the opaque placeholders content, because they have none.

## What it is not

No independence theorem is proved here. The former certificates for Cohen forcing, the constructible universe, and the independence of the continuum hypothesis were axioms over the opaque scaffolding — statements the framework could not support — and they are quarantined, word for word, in `Quarantine/IndependenceFramework.lean`, together with a Gödel-sentence placeholder that an earlier repair had converted from an opaque definition into an axiom. Gödel's incompleteness theorems and Cohen's forcing are cited in this project as literature. They are not claimed as formalized here.
