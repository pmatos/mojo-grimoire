# Current decisions: moving the pin

This page continues [conformance.md](conformance.md) with how the reference
compiler moves forward to a newer nightly
([semantics.md](semantics.md#the-reference)).

The first large move, to `1.4.0.dev2026121305` (#1392), took more than a
day, with `main` frozen until the last fix had landed. Finding out what had
changed took little of it. So the human ruled on 2026-12-15 (#1427) that the
pin moves first and the model is fixed afterwards.

## The move

One PR moves the pin. It starts only when
[`behind.json`](#programs-on-which-the-model-is-behind) is empty, and it:

- updates `scripts/install-mojo.sh`, the decision log,
  [semantics.md](semantics.md#the-reference), `MojoGrimoire.referenceMojo`
  and the version that the spec's introduction names
  ([spec.md](spec.md#the-spec-documents-the-language)). The human approves
  the wheels' hashes first (#1393);
- records the whole suite again with `scripts/conformance.py record`, and
  adds a pattern for each diagnostic that has no class;
- passes the [level sweep](conformance.md#optimization-levels),
  `scripts/conformance.py levels`;
- builds each program of [the parse rejections](conformance-parse-rejections.md)
  again and compares its first error with their list;
- checks each entry of the spec's Appendix A again against the new pin
  ([spec.md](spec.md#appendix-a));
- files an issue for each cause of a new disagreement, and lists its
  programs in `behind.json`.

The fixes are then ordinary PRs, in any order.

Rejected: one branch that holds the move and every fix, with `main` frozen
until it merges, as in #1392.

## Programs on which the model is behind

`tests/conformance/behind.json` lists the programs on which the model is
behind the compiler since the last move, each with the number of its open
issue. `scripts/conformance.py check` lets a listed program disagree, also
when the model does not read the program's new syntax yet. It fails when:

- a listed program agrees, so the PR that fixes it takes it off the list;
- a listed program gets stuck or crashes the model, which no move of the
  pin causes by itself, or the compiler's diagnostic has no class;
- an entry names no program, names one of `known.json`, or has no issue.

The list excuses nothing else. `record` and `levels` still refuse a program
whose result differs between optimization levels, since only a ruled
compiler bug excuses that. Gate GM needs the list empty.

The `behind-list` hook, `scripts/conformance_lists.py`, compares the list
with the one on `main`. It fails a PR that adds a program while the pin
stays the same, and a PR that moves the pin while `main`'s list still has
programs. So the list only shrinks between two moves, and a disagreement
that a later change causes cannot hide in it. CI gives the hook the first
parent of the merge as the base. Locally it takes the merge base with
`origin/main`.

Rejected: entries in `known.json`, which holds only ruled compiler bugs; and
a list that any PR may extend, which would let a regression through.

## What a fix must cover

A fix for a listed program makes its programs agree. It accepts no new
invalid program, rejects no new valid one, and changes no output that the
base had right. It may report a different error first in rare programs that
are rejected either way, with an issue that tracks them. Any other wrong
order of errors that its review finds becomes an issue of its own. The human
ruled this on 2026-12-15 (#1427, #1408).

Rejected: fixing every wrong order of errors that a review finds before the
merge, which took most of the time of #1392.
