# Current decisions: moving the pin

This page continues [conformance.md](conformance.md) with how the reference
compiler moves forward to a newer nightly
([semantics.md](semantics.md#the-reference)).

The first large move, to `1.4.0.dev2026121305` (#1392), took more than a
day, with `main` frozen until the last fix had landed. Finding out what had
changed took little of it. So the human ruled on 2026-12-15 (#1427) that the
pin moves first and the model is fixed afterwards.

The human chooses the version. For the last move, they also approved the
wheels' hashes before it landed (#1393).

## The move

One PR moves the pin. It starts only when
[`behind.json`](#programs-on-which-the-model-is-behind) is empty. Its steps:

1. Update the version in `scripts/install-mojo.sh`, the decision log,
   [semantics.md](semantics.md#the-reference), `MojoGrimoire.referenceMojo`
   with its test, and the spec's introduction
   ([spec.md](spec.md#the-spec-documents-the-language)). Search the
   repository for the old version: `AGENTS.md`, `README.md`,
   [conformance.md](conformance.md#running-the-reference-compiler) and Lean
   comments name it too. Keep it where it records history.
2. Record the suite again with `scripts/conformance.py record`, then the
   programs of `tests/gm/` and `tests/sweep/`, which it takes only by name.
   A program that `record` refuses keeps its old result, so compare its list
   of refused programs: each is a compiler bug or a program to change.
3. Add a pattern for each diagnostic that has no class. A message that fits
   no class of the model is a question for the human.
   Then record
   [the random statements](conformance-generated.md#random-statements) again
   with `scripts/conformance_statements.py record`, which took 40 minutes for
   this pin. It writes nothing while a diagnostic has no class.
4. Run the [level sweep](conformance.md#optimization-levels),
   `scripts/conformance.py levels`.
5. Build each program of
   [the parse rejections](conformance-parse-rejections.md) again and compare
   its first error with their list.
6. Run the reproducers of `docs/conformance/compiler-bugs/` again. A bug
   that is fixed leaves `known.json`, since `check` fails on an entry that
   agrees.
7. Check each entry of the spec's Appendix A again, and add one for each new
   gap ([spec.md](spec.md#appendix-a)).
8. Check what the comments of the tests say about the compiler again, since
   no hook does.
9. Sort the programs that now disagree by cause, and file an issue for each
   cause. List the programs in `behind.json`.

A cause that looks like a compiler bug is a question for the human. Its
programs are listed under that `human-ready` issue until the ruling. Then
they move to `known.json` with a decision-log entry, or the model is fixed.

The fixes are ordinary PRs, in any order. An open PR that recorded programs
with the old compiler records them again after the move.

Rejected: one branch that holds the move and every fix, with `main` frozen
until it merges. The human had chosen that for #1392 (#1393), and the ruling
on #1427 replaces it.

Two more parts of the ruling are still to come (#1427): a scheduled run of
the suite on new nightlies, and scripts for steps 5, 7 and 8.

## Programs on which the model is behind

`tests/conformance/behind.json` lists the programs on which the model is
behind the compiler since the last move, each with the number of its open
issue, as in `"lists/insert": 1430`. `scripts/conformance.py check` lets a
listed program disagree, and fails when it agrees, so the PR that fixes it
takes it off the list. Only a move of the pin adds a program, and the next
move needs the list empty. The human ruled this on 2026-12-15 (#1427).

The `behind-list` hook, `scripts/conformance_lists.py`, keeps the last two
rules. It compares the list with the one on `main`: CI gives it the first
parent of the merge as the base, and locally it takes the merge base with
`origin/main`. A move counts only when the version, the version line and
every hash of `scripts/install-mojo.sh` change together with
`MojoGrimoire.referenceMojo`. So a later change cannot add its own disagreement. It can
still change how a listed program fails, which `check` does not notice.

These details are choices of the change that added the list, not rulings:

- A listed program may disagree because the model does not read its new
  syntax yet. It fails `check` when it gets stuck or crashes the model, or
  when the compiler's diagnostic has no class.
- An entry that names no program, or one of `known.json`, fails `check`.
  Nothing checks that the issue is open.
- The list excuses nothing in `record` and `levels`: only a ruled compiler
  bug excuses a result that differs between optimization levels.
- A listed program cannot be renamed, and the fix that took it off the list
  cannot be reverted as it is, since both add a name. A move can be reverted
  only once its list is empty.
- The explorer shows a listed program as a disagreement.

Gate GM needs the list empty, since it excepts only `known.json`
([process.md](process.md), ADR-2026-12-13-1320).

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
