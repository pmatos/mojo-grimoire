---
name: verify
description: Says which checks to run here before a push, and which ones to leave to CI on a draft PR. Use before pushing a change, before marking a PR ready, or when asked to verify, check or test the work.
---

# Verify a change

Check here what is quick and what CI does not run on a pull request. Then push,
open a draft PR and let CI do the rest. On every PR, drafts included, it runs
the slow hooks `lean-build` (the whole build, its tests and the axiom check),
`conformance`, `probes` and `appendix`. Do not run these four here first: run
one only to reproduce a failure.

This skill adds no check. Each one is also a hook that CI runs.

## Before a push

1. **Hooks.** `./scripts/ensure-hooks.sh`
2. **The model**, when the change touches `lean/`. Build its executable, with
   the guards of `scripts/build-lean.sh`:

   ```sh
   (
     for v in $(git rev-parse --local-env-vars); do unset "$v"; done
     unset GH_TOKEN GITHUB_TOKEN
     export GIT_CEILING_DIRECTORIES="$PWD/lean/.lake/packages" LAKE_ARTIFACT_CACHE=false
     cd lean && lake build --wfail mojo-grimoire
   )
   ```

   Add the test modules that you changed as further targets, such as
   `MojoGrimoireTest.Parse.TextIters`.
3. **The probes of your feature**, when the change touches `lean/` or them:

   ```sh
   model=$PWD/lean/.lake/build/bin/mojo-grimoire
   python3 scripts/sweep.py --base "$model" --head "$model" tests/sweep/FEATURE
   ```

   As many may disagree as the lists `behind.json` name for that folder. With
   the executable of `main` as `--base`, it also names each program that
   agreed there and no longer does.
4. **The fast hooks.**
   `pre-commit run --all-files --hook-stage pre-push --show-diff-on-failure`

   Run `git add` on new files first: the hooks read only tracked files.

A change that touches neither `lean/` nor `tests/` needs only steps 1 and 4.

## After the push

Open the PR as a draft and wait for its checks: `gh pr checks N`. When one
fails, read its log with `gh run view RUN --log-failed`, reproduce only that
failure here, fix its cause and push again. A push cancels the run before it,
so put the fixes that you have into one push.

A program that disagrees is a question about its feature's rule
([the rule loop](../../../docs/decisions/process-rule-loop.md)). Never change
its result, or what excuses it, to get past a check.

## Before you mark the PR ready

- Its own checks pass on its last commit.
- **The spec** passes here, when the change touches `lean/` or `docs/spec/`:
  `scripts/build-spec.sh`. CI builds it only in the merge queue, where a
  failure takes the PR out. Run it once the Lean has settled, such as while CI
  checks the push. When a fingerprint changed, read the prose of that block
  against the Lean before you write the new one.

Proofs are not part of this: the nightly run builds `proofs/`, and a change to
`lean/` does not wait for it.

## What needs the compiler

CI has no compiler, and no step above needs one. These do:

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
theorems, the programs, the tests. Claim no check that has not passed. After a
third failed round on the same failure, stop
([the rule](../../../docs/decisions/process-verification.md#three-failed-rounds-then-stop)).
