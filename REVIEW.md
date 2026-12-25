# Review instructions

The pm-risk skill reads this file from the PR's base branch, never from the
PR itself, and pm-cr reads it as review instructions. AGENTS.md holds the
rules; this file names the paths that need a deeper review, and what a review
checks for the paths that a diff touches (see `docs/decisions/process.md`).

## High-stakes paths

A change to any of these paths rates at least `high` for merge risk, so it
gets a deep review. The human chose the list on 2026-11-18. It covers the
model's semantics, and the files that decide what it means for the model to
agree with the compiler.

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

## Rules by path

A review of a diff that touches these paths checks what the rule asks, and
says in the review what it found. A rule that is broken sends the PR back.
The human approved this list on 2026-12-25 (#290), and approves any change to
it, as for the one above.

| When the diff touches | The review checks |
| --------------------- | ----------------- |
| `lean/MojoGrimoire/Interp/` | Every new way to fail is an explicit run-time error or the end of the fuel. It is never a panic, a default value, or a result that looks like a normal one. |
| `lean/MojoGrimoire/Check/`, `Elab/`, `Parse/` | The change states the feature's rule. It is no special case that fits only the programs that were wrong. |
| A new or changed recorded result in `tests/` | It came from `scripts/conformance.py record` through the wrapper at the pin. Where the compiler runs, record a few of them again: nothing changes. |
| `tests/conformance/known.json`, `docs/conformance/compiler-bugs/` | Each program excused has a decision-log entry that the human ruled, and the program shows that very bug. |
| A `behind.json` | Each new entry names the issue of the feature whose rule the program breaks, and the PR says why the model is behind. |
| A new `theorem` | Its statement is not vacuous: some program meets the hypotheses, which a test shows, and the conclusion does not follow from them alone. |
| `.pre-commit-config.yaml`, `.github/workflows/`, a script that a hook runs | No check runs on fewer files, passes more, or stops being required, unless the PR says so and why. |

One rule goes with a result, not a path. When the model and the compiler print
different output, the program was also built at `-O0` before the model
changed. When the levels disagree, it is a likely compiler bug, and the model
does not follow it (the human's ruling of 2026-11-21, #242).
