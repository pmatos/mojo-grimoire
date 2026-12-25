# Current decisions: process, verification

This page continues [process.md](process.md) with how a change is verified.
The human approved these practices on 2026-11-24, as the plan of #287.

## Three failed rounds, then stop

After three failed rounds on the same proof, the same fix or the same review
finding, the agent stops. It files a `human-ready` issue, or updates the one
there is, with what it tried and why each round failed, and continues other
work. The human approved this on 2026-11-24 (#291).

- A round is one attempt that was built and checked, or one review that sent
  the PR back.
- The agent never weakens a theorem, adds a `known.json` entry or narrows the
  suite to get past the third round.
- The rule stops retries, not size. Work that is large but advances goes on,
  in parts ([one issue, several PRs](process.md#one-issue-several-prs)).

An agent that keeps retrying burns time and can drift into weakening what it
has to show. #202 needed three deep reviews, each with new findings, before
the human ruled that issues split into parts.

## Repeated misses become rules

When a review finds the same kind of mistake in a second PR, the agent
proposes a rule for `AGENTS.md`, or a check, in a `human-ready` issue that
names both PRs. The human rules, and only then does the rule land. The human
approved this on 2026-11-24 (#291).
