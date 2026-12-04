# Every change reaches main as a squash-merged PR with a Conventional Commit title, up to date with main

Status: accepted
Tier: direction; area: process

## Decision

- Two repository rulesets on `main`, versioned in `.github/rulesets/`, gate
  every change. `main.json` requires a pull request, squash merges, linear
  history and the `pre-commit` and `PR title` checks, and blocks force
  pushes and deletion, for Mergify too.
  `main-updates.json` holds only the `update` rule, which the Mergify app
  bypasses: nobody else, admins included, moves `main`. In an emergency the
  human edits the rulesets in GitHub settings, then restores them from the
  files.
- The live rulesets follow the files: `gh api` creates each (POST
  `repos/pmatos/mojo-grimoire/rulesets`) or edits it (PUT `.../rulesets/<id>`)
  with `--input <file>`, and the result is read back.
- PRs land through Mergify's serial queue (`.mergify.yml`), one at a time.
  Mergify merges `main` into a PR, waits for the required checks on that head
  and squash-merges it, so the rulesets need not require a PR to be up to
  date. The commit on `main` is `<PR title> (#N)`, and the branch is deleted.
- Agents open PRs as drafts and mark them ready once reviewed. Mergify queues
  every PR that is not a draft and that the owner, `pmatos`, opened; an agent
  reviews and queues a PR from Dependabot or a fork by hand.
- Commit messages and PR titles are Conventional Commits. One checker,
  `conventional-pre-commit`, runs as the local `commit-msg` hook and, in CI,
  against the PR title, through the same `.pre-commit-config.yaml`.
  Dependabot's commit prefix is `ci`.

The human ruled the queue, the split rulesets, the drafts and the
Dependabot exception on 2026-12-04 (#526).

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
- **Batched queue runs.** A batch merges PRs whose own heads were never
  checked on the `main` they land on.
- **One ruleset with Mergify as bypass actor.** A bypass skips every rule of
  its ruleset, so Mergify's merges would escape squash-only and linear history.
- **The up-to-date rule with no bypass actor.** Anyone could still merge a
  green PR outside the queue, and each merge left every other PR out of date.
- **Queueing only on request.** A manual step after every review.
- **commitlint, as jsse uses.** A second implementation in Node that could
  disagree with the local hook.
- **Also lint commits pushed to `main`.** Every commit on `main` is a squash
  whose header is the PR title, which is already checked.
