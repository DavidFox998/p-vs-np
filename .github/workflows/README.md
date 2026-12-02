# workflows — the automated jobs

Three GitHub Actions workflows live here. In plain language, a workflow is a recipe a robot follows when something happens in the repository — a push, a pull request, a timer.

## What's in it

- `lean.yml` — **the build check.** On every push and pull request to `main`: installs the Lean toolchain pinned in `lean-toolchain`, fetches the Mathlib cache, and runs the build.
- `manifest-locked.yml` — **the ensemble manifest check.** On pushes, pull requests, and a daily timer: verifies this repository against the Opera Numerorum ensemble manifest held by the bridge repository.
- `notify-bridge.yml` — **the doorbell.** On every push to `main`: notifies the bridge repository (`rh-p5-bridge-14`) so the ensemble chain re-lock runs promptly instead of on its weekly schedule.

## What it is not

These jobs keep the repository tidy and the ensemble in sync. They are not the audit. The Axiom-Zero verification behind the current record — every module built, zero axiom declarations, zero real sorrys, axiom prints on every cited theorem — was run and reported separately, and is described in the presentation (P1.html at the repo root).
