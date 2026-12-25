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
   comments name it too. Keep it where it records history. The move changes
   no other module of `lean/MojoGrimoire/`, comments included
   ([why](process-verification.md#a-change-does-not-edit-its-judge)).
2. Record the suite again with `scripts/conformance.py record --batch`
   ([programs built together](#programs-built-together)), then the
   programs of `tests/gm/`, which it takes only by name, and `tests/sweep`,
   a directory that it takes whole.
   A program that `record` refuses keeps its old result, so compare its list
   of refused programs: each is a compiler bug or a program to change.
3. Add a pattern for each diagnostic that has no class. A message that fits
   no class of the model is a question for the human.
   Then record
   [the random statements](conformance-generated.md#random-statements) again
   with `scripts/conformance_statements.py record`, which took 40 minutes for
   this pin. It writes nothing while a diagnostic has no class.
4. Run the [level sweep](conformance.md#optimization-levels),
   `scripts/conformance.py levels --batch`.
5. Run `scripts/conformance_rejections.py record`, which builds each program
   of [the parse rejections](#parse-rejections) again and lists each first
   error that changed, and then its `check`. Correct the pages' tables.
6. Run the reproducers of `docs/conformance/compiler-bugs/` again. A bug
   that is fixed leaves `known.json`, since `check` fails on an entry that
   agrees.
   Run every program and variant of each unfiled draft too, and correct the
   draft's outputs and version, since the human files that text as it is.
   Check the state of each Modular issue and pull request that a draft
   names, reverts included.
7. Run `scripts/conformance_appendix.py`, which lists the
   [examples of Appendix A](#the-examples-of-appendix-a) that are out of date
   or whose result changed. Correct or remove their entries, and add one for
   each new gap ([spec.md](spec.md#appendix-a)).
8. Run `scripts/conformance_claims.py`, which lists the tests whose
   [claims about the compiler](#claims-in-the-tests) may no longer hold, and
   correct their comments.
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

One more part of the ruling is still to come (#1427): a scheduled run of the
suite on new nightlies.

## The examples of Appendix A

Each entry of the [appendix](spec.md#appendix-a) shows a program on which the
spec and the compiler differ. A move of the pin, or a fix of the model, can
make an entry out of date. On its first run, on
2026-12-17, `scripts/conformance_appendix.py` found four entries whose gap was
closed, and two that were half closed. By 2026-12-23, 22 more entries had
gone out of date.

The script runs each example with the model and with the new compiler, at the
default level and at `-O0`. It lists each example on which the two agree, and
with `--old` also each whose result changed between the compilers. It does not
read what the text claims, so read the text of a listed entry against the
results.

`scripts/conformance_appendix.py record` runs the same and keeps the compiler's
results in `docs/conformance/appendix/`, one `.json` file for each example. The
`appendix` hook then runs the model alone, on every PR
(`scripts/conformance_appendix.py check`, less than a second once the model is
built). It fails when the model gives an example's recorded result, and prints
the files to delete, or the command that records a corrected example. A PR that
adds an entry, or changes its example, records it. One file for each example
keeps PRs that fix different gaps from conflicting. The check ignores a result
whose entry is gone, and `record` with no entry named deletes it: otherwise a
PR that deletes an entry would fail once another merges with its result.
Rejected: running the compiler in the check, which takes about a minute and
which CI does not install.

Many examples leave out the declarations that the text describes. Such an
example has a companion in `docs/conformance/appendix/`: a whole program with
the example's lines, in order, named as the entry. The companions are not under
`tests/`, where the Lean suite expects each program that the model accepts to
pass the recheck after elaboration: some entries show that the model fails it. The script fails when a
companion lacks a line of its example, when an example needs a companion and
has none, and when a companion has no example. An example counts as incomplete
when it has no `main`, when one of its lines ends in `...`, or when the compiler reports an unknown name and the
entry does not name the class `unknownVariable`.

The script also fails when a run gives no result: one that times out, a model
that does not start, or a compiler that ends without an error of its own. Only
an entry that says that the compiler crashes allows the last. Two syntax
errors agree when they name the same line.

No hook runs it, since it needs the compiler.

## Parse rejections

The suite never matches a syntax error of the model with a compiler result
([the list](conformance-parse-rejections.md#the-list)), so the programs that
the compiler rejects while parsing are in `tests/parse/` instead, in the form
of the suite's
[shared setups](../../tests/conformance/README.md#programs-that-share-their-setup).
Each has the line and the text of the compiler's first error. Each names the
row of the pages' tables that it stands for, or `prose` for a claim in the
text. Not every claim in the text has a program yet.

`scripts/conformance_rejections.py record` needs the compiler. `check` needs
only the built model. It fails when the model reports no syntax error on the
recorded line, or does not run a program that the compiler accepts. It also
fails when a row has no program, or a program names a row that the page no
longer has. `excused` names a decision-log entry or an issue for a known
difference, and `check` fails once the difference is gone.

`check` does not compare the error text in the tables, so read it when
`record` lists a change. Every program ends in a newline, so a guard for a
file without one has no program.

No hook runs `check`: the guards already pin the model's side in every build,
and a new check in CI needs the human's word.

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

## Claims in the tests

Many comments in `lean/MojoGrimoireTest/` say what the compiler does with the
program of a `#guard`. No build checks them, since the guard runs only the
model. `scripts/conformance_claims.py --old WRAPPER --new WRAPPER` takes both
compilers, so install the new one beside the old one. It collects every
program that a guard parses, builds and runs it with both at the default
level, and prints each guard with a changed result under its comment.
Whether the comment still holds is for the reader to say. Check claims about
`-O0` by hand.

It also lists the guards of which no program ran, such as those that build a
program directly, in the modules that name the compiler. Check those by hand,
and the claims in the decision pages too. It needs the Lean package built at
the same commit.

Rejected: recording the compiler's result for each guard, as the suite does.
That would keep thousands of results that only a move of the pin reads.

## The weekly run

Each Monday, `.github/workflows/nightly-mojo.yml` runs the suite and the
probes of `tests/sweep/` on the newest nightly and posts what changed from
the pin to #1606. The human ruled
on 2026-12-17 (#1503) where it runs and what it may install.

- It runs on GitHub's machines, never on the human's. Only there may a
  nightly whose wheels have no approved sha256 be installed. A first job
  picks the newest nightly for which Modular's index lists all three
  wheels (`scripts/install-mojo.sh --newest-nightly`), so that every job
  installs the same one. `scripts/install-mojo.sh --nightly VERSION` checks
  each wheel against the sha256 that the index gives and prints it. A move
  of the pin still needs approved hashes.
- Nine jobs install the pin and the nightly. Eight each build an eighth of
  the programs on the nightly, at the default level and at `-O0`, most of
  them [together](#programs-built-together); the ninth
  builds every compiler bug's reproducer on both compilers, at both levels,
  and writes to its log, for each and each level, whether it changed.
  Each job may only read the repository and holds no secrets. The
  compilers run as a user without sudo, which cannot read the job's token
  or write to the Actions cache. The job kills every process of that user
  before it uploads the result, which it reads as that user.
- A separate report job runs no compiler. It reads the nine files as data
  and comments on #1606. Each string that a compiler printed goes into a
  code block, and the comment is cut to fit GitHub's limit. The job's log
  holds every change, each on a line of JSON. A job that failed or timed out
  shows as a file that did not report.

`scripts/conformance_nightly.py` does both parts. A program is listed when
its outcome, output or class differs from the one recorded on the pin, when
its two levels differ, or when it gives no result. A new message of the
same class is no change, but a new first error of a rejection with no class
is. A program that a ruled compiler bug names may differ between levels, as
recording allows; its result at `-O0` is compared with the pin's at `-O0`
instead, so that a fix at that level shows. A reproducer whose two builds on
the pin disagree, as D-0029's do, is compared by outcome and class only.

Nothing the run produces is recorded: a change that matters gets its own
issue or a probe under `tests/sweep/` (ADR-2026-12-17-0750), and the pin
moves only as described above.

## Programs built together

On 2026-12-23 the suite and the sweep held 46,619 programs, and five of the
eight shares of the weekly run did not finish in 150 minutes. Nearly all of the
time went to about 28,000 programs that finish: each took about 4 seconds of
processor time at each level, most of it for what every program needs, while a
rejection takes a fifth of a second. A build of 200 programs takes about as
long as four builds of one, or as fourteen at `-O0`.

So `scripts/conformance_batch.py` answers one question for many programs at
once: does the new compiler repeat the recorded result? A batch vouches for a
program in two steps:

1. The compiler accepts it as a module of a package (`mojo precompile`), where
   it checks every declaration.
2. In one binary for the whole batch, with each program's text unchanged, its
   `main`, run in a process of its own, prints the recorded lines, leaves the
   recorded files and exits with 0. This holds at each level that the command
   compares.

The first step is needed. A build checks only what `main` needs of a module
that it imports: of 441 programs that the pinned compiler rejects, 67 built in
a batch without an error.

A batch never gives a new result. Every program that it does not vouch for is
built by itself, as before: one that prints other lines, that the compiler
rejects, or that was in a batch that crashed the compiler and was too small to
halve again. So are the programs that do not fit: those with a recorded
rejection or failure, several files, input or flags of their own, and those
that a ruled compiler bug names.

What is left is a change that shows only when a program is built by itself,
such as other code from the optimizer. So one in 20 of the programs that the
batches vouch for is built by itself too, others each week, and the report
says how many of them changed. If any did, run again with `--batch 0`, which
builds every program by itself. `record --batch` does the same with one in 20,
and fails when one of them changed.

Rejected: rejected programs in batches, which would save little, since they are
fast by themselves, and whose first error could come out in another order. Also
rejected: all programs of a batch in one process, where a crash hides the rest
and one program can change the memory that the next one finds.
