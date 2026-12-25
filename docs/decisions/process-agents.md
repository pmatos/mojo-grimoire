# Current decisions: process, several agents at once

This page continues [process.md](process.md) with how several agents work on
the repository at the same time.

## Several agents at once

Several agents run on this repository at once, and the merge queue lands
PRs more slowly than they write them. On 2026-12-13 about fifty reviewed PRs
had waited as drafts for up to fourteen hours, ten conflicted with `main`,
and two agents had fixed the same issue (#1203 and #1265 for #1193). The
human chose these rules that day:

- The agent that reviewed a PR marks it ready once its checks pass; nobody
  holds a reviewed PR as a draft.
- An issue is claimed with `in-progress` (or the `sym:claimed` and
  `sym:running` labels of the tool that uses them), `agent-ready` comes off
  while it is claimed, and an issue that an open PR names is taken.
- Any number of open PRs may change the same module of `lean/`. Those whose
  Lean conflicts merge in the order they were opened, and a finished change
  opens as a draft at once to take its place
  ([the command](#prs-that-conflict-with-yours)).
  The queue tests the merged tree, so this only saves rework. It replaces,
  on 2026-12-23, one open PR at a time on seven hot modules, which landed
  one an hour while 18 agents waited. Rejected: keeping a conflicting change
  local, where nobody saw it and later PRs kept passing it.
- An agent with four unmerged PRs, or any agent while more than fifteen
  ready PRs wait, starts no new issue and fixes conflicts and queue
  failures instead.

Rejected: holding reviewed PRs as drafts for an orchestrator to admit one at
a time, which left the queue idle about 22 of 48 hours while PRs waited.

## PRs that conflict with yours

Commit your change, then run this in the repository. It prints the Lean files
in which each open PR conflicts with yours:

```sh
repo=repos/pmatos/mojo-grimoire/pulls
for n in $(gh api "$repo?state=open&base=main&per_page=100" --jq \
    '.[] | select(.head.ref | startswith("mergify/") | not) | .number'); do
  git fetch -q origin "refs/pull/$n/head" && echo "#$n" &&
    git merge-tree --write-tree --name-only --no-messages HEAD FETCH_HEAD |
      grep '^lean/'
done
```

If it prints a file for a PR with a lower number, yours stays a draft until
that one has merged.

## Groups of features

Three to five finished features that conflict may land as one PR, with one
commit on `main` that names each of them. The human chose this on 2026-12-23.
That day 31 of the 37 open PRs on the model conflicted in Lean with an older
one, and the longest chain of them had 22. Each PR of a chain has to pass the
checks alone, after the one before it, and a group passes them once.

- One agent joins the group on a branch of its own, by merging the branches
  of the features. The body of the group's PR has a section for each feature,
  and names each PR that it holds.
- Nobody pushes to a PR in the group meanwhile. It stays a draft, and is
  closed once the group is on `main`. Work that is left for its feature goes
  in a PR of its own.
- Each feature was reviewed in its own PR, so the review of the group covers
  how the features join. A readable block whose fingerprint in the join is
  that of neither side is read again against the Lean. Programs that use the
  features together run on the model and on the compiler, and the join is
  compared with all the recorded results.
- A PR that is already ready stays out of a group, and lands by itself.

The cost is that a fault in one feature holds back the group, and that
`git revert` takes back all of it. So a group has at most five features.
