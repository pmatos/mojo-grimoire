# Every change reaches main as a squash-merged PR with a Conventional Commit title, up to date with main

Status: accepted
Tier: direction; area: process

## Decision

- Two repository rulesets on `main`, versioned in `.github/rulesets/`, gate
  every change. `main.json` requires a pull request, squash merges, linear
  history and the `pre-commit` and `PR title` checks, and blocks force
  pushes and deletion, for Mergify too.
  `main-updates.json` holds only the `update` rule, which the Mergify app
  bypasses: nobody else, admins included, moves `main`. The live rulesets
  follow the files (`gh api` with `--input <file>`, then read back); in an
  emergency the human edits them in GitHub settings, then restores them.
- PRs land through Mergify's queue (`.mergify.yml`), in order. Mergify
  tests up to four queued PRs at once, merged onto `main` and onto any batch
  it is testing ahead of them, and up to two batches at a time. When a
  batch's required checks pass it squash-merges each PR; when they fail it
  splits the batch to find the PR that broke it. So the rulesets need not
  require a PR to be up to date. The commit on `main` is `<PR title> (#N)`,
  and the branch is deleted.
- Agents open PRs as drafts and mark them ready once reviewed. Mergify queues
  every ready PR that the owner, `pmatos`, opened, again after each push; an
  agent queues any other PR, such as Dependabot's or a fork's, by hand after
  review. A conflict resolution that writes new code is reviewed first.
  Only the human queues a PR that changes the pinned statements or what
  checks them (ADR-2026-12-05-0915).
- Commit messages and PR titles are Conventional Commits. One checker,
  `conventional-pre-commit`, runs as the local `commit-msg` hook and, in CI,
  against the PR title, through the same `.pre-commit-config.yaml`.
  Dependabot's commit prefix is `ci`.

The human ruled these on 2026-12-04 (#526), and chose batches on
2026-12-13.

The human asked on 2026-11-15 for this repository to be set up as jsse and
funk are, with `main` protected and Conventional Commits.

## Why

Agents commit to this repository. Every change must be reviewable and gated by
CI, history on `main` must stay linear and readable, and commit messages must
be machine-readable. Checks that ran on an older `main` no longer describe
what a merge produces. funk reached these rules first, and this repository
adopts them as they stand there.

## Rejected alternatives

- **GitHub's merge queue.** GitHub offers one only to repositories that an
  organization owns, and the repository stays on the human's account.
- **One PR per queue run.** At about 19 minutes a run, the queue landed at
  most about three PRs an hour, fewer than the agents opened, so ready PRs
  waited for hours and drifted into conflicts. Batching was first rejected
  (#526) because it needed the up-to-date rule off; that rule is off now,
  and only Mergify can move `main`, so nothing merges outside the queue.
- **One ruleset with Mergify as bypass actor.** A bypass skips every rule of
  its ruleset, so Mergify's merges would escape squash-only and linear history.
- **The up-to-date rule with no bypass actor.** Anyone could still merge a
  green PR outside the queue, and each merge left every other PR out of date.
- **Queueing only on request.** A manual step after every review.
- **Auto-queueing every ready PR but Dependabot's.** A ready PR from a fork
  would merge unreviewed once its checks pass.
- **commitlint, as jsse uses.** A second implementation in Node that could
  disagree with the local hook.
- **Also lint commits pushed to `main`.** Every commit on `main` is a squash
  whose header is the PR title, which is already checked.
