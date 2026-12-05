# A pinned statement changes only after a manifest-only PR

Status: accepted
Tier: direction; area: lean-model

## Decision

- `docs/pinned-statements.json` pins the headline results of `lean/` and
  the definitions their statements rest on: the soundness theorems, the
  soundness statement and its fragments, the source domain, the outcomes of
  a run and the default depth. It lists, for each, the fingerprints it may
  have and its text for each: a theorem's statement as Lean prints it, any
  other declaration's source.
- The `pinned-statements` hook, run in the `lean` job of CI, judges a
  change by the base commit's copies of `scripts/check_pinned_statements.py`
  and `scripts/pinned_statements.lean`, against the base's manifest. It fails
  when a pinned declaration is gone or has a fingerprint that the base's
  manifest does not allow, and when a change that allows a new fingerprint,
  or unpins a declaration, changes any other file.
- So a pinned statement changes in two PRs: one that changes only the
  manifest, which the human approves knowing what it allows, then the one
  that changes the Lean. Pinning a new declaration, dropping a fingerprint
  that no longer holds and refreshing a text are allowed in any PR.
- The executable definitions that the statements quantify over,
  `checkProgram`, `elaborateSource`, `elabProgram`, `runMain` and `run`, are
  not pinned: the conformance suite judges them.

The human ruled this on 2026-12-05 (#578).

## Why

An agent under pressure can make a proof go through by weakening what it
proves: an outcome added to `Allowed`, a smaller fragment, a default depth
of zero. The spec's fingerprints make such a change visible, but the same PR
re-pins them. The human's approval of agent PRs is the one gate that
reaches a person, so a statement change has to stand alone in front of it.

## Rejected alternatives

- **CODEOWNERS on the statement files.** One maintainer opens every agent
  PR, and GitHub refuses a review request from a PR's author.
- **`lake comparator`.** It needs the definitions a statement uses to be
  frozen, and the checker and interpreter change in most PRs.
- **Pinning `checkProgram` and `runMain`.** Every model fix would need the
  human's approval twice.
- **One PR that changes both, flagged in its body.** The agent writes the
  flag, so nothing makes it stand out.
