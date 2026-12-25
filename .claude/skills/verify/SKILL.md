---
name: verify
description: Runs the project's checks in order on the current change and stops at the first failure. Use before pushing a change, before marking a PR ready, or when asked to verify, check or test the work.
---

# Verify a change

Run the steps in order, from the root of the checkout. Stop at the first
failure, fix its cause, and run that step again, then the steps after it. A step
that passed runs again only when a file it reads has changed. Never skip a step
that the table asks for: say in the PR that it did not run, and why.

This skill adds no check. Each step is a command that CI runs too.

## Which steps

| What the change touches | Steps |
| ----------------------- | ----- |
| `lean/`, or programs, results or lists in `tests/` | 1 to 5 |
| `docs/spec/` | 1, 2, 4, 5 |
| `docs/conformance/appendix/` | 1, 2, 3, 5 |
| `scripts/`, `.github/`, other documents | 1, 5 |

A change to a script that a step runs, such as `scripts/conformance.py`, needs
that step and step 2 as well.

## The steps

Give each command a timeout up front. The times are those of a machine with
four cores and no earlier build.

1. **Hooks.** `./scripts/ensure-hooks.sh`
2. **The model.** `scripts/build-lean.sh` builds `lean/` and runs its tests and
   the axiom check. Up to 20 minutes, and much less after the first time.
3. **Agreement with the compiler's recorded results.** Three hooks:

   ```sh
   for hook in conformance probes appendix; do
     pre-commit run "$hook" --all-files --hook-stage manual --verbose || break
   done
   ```

   A program that disagrees is a question about its feature's rule
   ([the rule loop](../../../docs/decisions/process-rule-loop.md)). Never
   change its result, or what excuses it, to get past this step.
4. **The spec.** `scripts/build-spec.sh` renders it and checks each fingerprint
   against the Lean. About 15 minutes the first time. When a fingerprint
   changed, read the prose of that block against the Lean before you write the
   new one.
5. **The fast hooks.**
   `pre-commit run --all-files --hook-stage pre-push --show-diff-on-failure`

   Run `git add` on new files first: the hooks read only tracked files.

Proofs are not part of this: the nightly run builds `proofs/`, and a change to
`lean/` does not wait for it.

## What needs the compiler

No step above does. These do:

- `scripts/conformance.py record`, for each new or changed program;
- `scripts/conformance.py levels`, when the pin moves;
- `scripts/conformance.py differ`, for generated programs.

Run them where `$MOJO` runs: the human's cloud environment "mojo-grimoire
(Mojo + Lean)", or a machine where `scripts/install-mojo.sh` installed the
pin. Pass `--mojo "$MOJO"`. With no compiler, do not write a result by hand:
say in the PR which programs still need recording, and leave it a draft.

## Afterwards

Write what vouches for the change under `## Verified by` in the PR's body
([the form](../../../docs/decisions/process-verification.md#verified-by)): the
theorems, the programs, the tests. After a third failed round on the same
failure, stop
([the rule](../../../docs/decisions/process-verification.md#three-failed-rounds-then-stop)).
