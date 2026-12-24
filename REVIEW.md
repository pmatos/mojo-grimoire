# Review instructions

The pm-risk skill reads this file from the PR's base branch, never from the
PR itself, and pm-cr reads it as review instructions. AGENTS.md holds the
rules; this file only names the paths that need a deeper review. The human
chose this list on 2026-11-18 (see `docs/decisions/process.md`).

## High-stakes paths

A change to any of these paths rates at least `high` for merge risk, so it
gets a deep review. The list covers the model's semantics, and the files that
decide what it means for the model to agree with the compiler.

- `lean/MojoGrimoire/Core/` (the core syntax)
- `lean/MojoGrimoire/Check/` (the checker)
- `lean/MojoGrimoire/Elab/` (the elaborator)
- `lean/MojoGrimoire/Interp/` (the interpreter)
- `lean/MojoGrimoire/Soundness/Statement.lean` and `proofs/MojoGrimoireProofs/Soundness/Source.lean` (the soundness statement and its fragments)
- `docs/pinned-statements/` (the statements that change only after the human approves and queues)
- `scripts/check-pinned-statements.sh`, `scripts/check_pinned_statements.py` and `scripts/pinned_statements.lean` (the pinned-statement check); with `.mergify.yml`, which leaves a PR that changes them for the human to queue
- `lean/MojoGrimoireTest/Gen/` (the generated-program tests that keep the soundness theorems from being vacuous)
- `lean/MojoGrimoire/Parse/` (the parser; parse-level rejections are pinned only by `#guard` tests, not by the suite)
- `scripts/conformance.py` (runs the suite and compares results)
- `tests/conformance/known.json` (accepted disagreements)
- `tests/conformance/behind.json` and `scripts/conformance_lists.py` (the programs that may disagree since the pin moved, and who may list one; added on 2026-12-16 for #1427)
- `tests/conformance/diagnostics.json` and `tests/conformance/diagnostics-*.json` (map compiler messages to error classes)
- `lean/MojoGrimoireCheck.lean` (the trusted-declaration check)
- `lean/MojoGrimoireTest/Axioms.lean` (the axiom check)
- `lean/MojoGrimoireTest/AxiomsGuard.lean` (the guard tests that pin what the axiom check excuses)
- `lean/MojoGrimoireTest/AxiomsBans.lean` (the guard tests for the bans of #544)
- `lean/MojoGrimoireTest/AxiomsTakeover.lean` (the guard tests that pin what could take the axiom check over)
- `scripts/build-lean.sh` (builds `lean/` and requires the axiom check's success line)
- `lean/lakefile.lean` (build options and targets)
- `.github/rulesets/` (the merge gate on main)
- `.mergify.yml` (how the queue merges into main)
- `.pre-commit-config.yaml` (every check the project runs)
