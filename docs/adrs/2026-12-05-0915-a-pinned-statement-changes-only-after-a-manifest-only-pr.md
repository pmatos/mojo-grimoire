# A pinned statement changes only after a manifest-only PR

Status: accepted
Tier: direction; area: lean-model

## Decision

- `docs/pinned-statements/` pins the headline results of `lean/` and the
  definitions their statements rest on: the soundness theorems, the
  soundness statement and its fragments, the source domain, the outcomes of
  a run, the default depth, and every definition of the model they refer
  to. It lists, for each, the statements it may have: a fingerprint with
  its text.
- It lists as `unpinned` the executable definitions that the statements
  quantify over, `checkProgram`, `checkElaborated`, `elaborateSource`,
  `elabProgram`, `elabStruct`, `runMain` and `run`: the conformance suite
  judges them.
- `scripts/check-pinned-statements.sh` judges a change by the base commit's
  copies of its scripts and manifest, and fails a change that allows more
  and changes any other file.
- So a pinned statement changes in two PRs: one that changes only the
  manifest, which the human approves knowing what it allows, then the one
  that changes the Lean.
- Mergify does not queue by itself a PR that changes the manifest or what
  checks it. The human queues it; an agent leaves it a draft.

The human ruled this on 2026-12-05 (#578) and, for the queueing, on
2026-12-07.

No pull request runs the check since 2026-12-13, when the proofs left the
PR gate (ADR-2026-12-13-1321): it needs them to build. On 2026-12-27 the
human ruled that the nightly run of the proofs checks the texts of the
soundness statements instead. A pinned statement still changes only with
the human's approval.

## Why

An agent under pressure can make a proof go through by weakening what it
proves: an outcome added to `Allowed`, a smaller fragment, a default depth
of zero. The spec's fingerprints make such a change visible, but the same
PR re-pins them. Agents work under the human's account, so only the human
queueing the PR shows that the human saw it.

## Rejected alternatives

- **CODEOWNERS on the statement files.** One maintainer opens every agent
  PR, and GitHub refuses a review request from a PR's author.
- **`lake comparator`.** It needs the definitions a statement uses to be
  frozen, and the checker and interpreter change in most PRs.
- **Pinning `checkProgram` and `runMain`.** Every model fix would need the
  human's approval twice.
- **A `pull_request_target` judge from `main`.** Lean code in the PR runs
  during the build and can tamper with it anyway.
