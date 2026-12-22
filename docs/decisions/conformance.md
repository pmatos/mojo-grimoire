# Current decisions: conformance

This page says what holds today for the differential tests against the Mojo
compiler. [conformance-classes.md](conformance-classes.md) continues it
with the classes of error that the compiler's diagnostics map to,
[semantics-loop-exits.md](semantics-loop-exits.md#break-and-continue-outside-a-loop)
with the class `notInLoop`, and
[conformance-generated.md](conformance-generated.md) with generated programs
and their differential run, `scripts/conformance.py differ`.

## The decision log

The model follows the compiler. A disagreement in which the model is wrong is
fixed in the model, and the PR that fixes it says what changed. After a move
of the pin, the fix may [come later](conformance-pin.md).
[The decision log](../conformance/decision-log.md) records only where the
model departs from the compiler. The only departure is a compiler bug, where
the model does exactly what the fixed compiler would do. The human ruled this
on 2026-11-16, and on 2026-11-19 ruled out spec decisions, where the
compiler's behaviour is incidental: "We cannot have a third option here." A
ruling is provisional until the human has discussed it with Modular
(ADR-2026-11-15-1907).

Each entry is a heading and a short summary in the log, which the checks
read, and its fields and evidence are on a page of its own,
`decision-log-dNNNN.md`, so that the log stays within the file-size
budget however many entries it lists (#853).

Rejected: spec decisions, which invent a behaviour that no fixed compiler
would have. Also rejected: logging every disagreement, model bugs included.
Their entries repeated what the fixing PR and the suite already record, and
hid the departures that matter. The reference is set on
[semantics.md](semantics.md#the-reference).

## Upstream reports

The human files every upstream report; no agent files or posts anything
on a Modular or Mojo repository (AGENTS.md). A likely compiler bug's
report lives in one place only, its record in
[compiler-bugs/](../conformance/compiler-bugs/): the draft in
`upstream.draft_text`, its status and, once filed, its link. A bug that
the human ruled a draft only, with no decision-log entry and so no entry
in Appendix A, such as the #846 hang (#793, 2026-12-10), gets a record
too, with `decision_log` null, named `issue-NNN.json` after the issue
that found it ([compiler-bugs.json](../conformance/compiler-bugs.json)
says how). A decision-log
page keeps the reasoning and links the record, which has the draft, the
status and the link; the page holds no draft text.

Issue #177 is the index: a table of the unfiled drafts, each with its
entry, or "draft only", its record and its status. Its list is kept
by hand, with no script or generator: the agent whose PR adds a draft,
or records that the human filed one, edits #177's body as part of that
work, once the PR has merged. The body names Modular issues only in code
spans, so that GitHub posts no cross-reference on their side. No other
issue holds a draft; a ticket opened for one is closed with a link to
its record once the draft is in it.

The human ruled on 2026-12-01: "the draft should go into the json file
we keep for possible bugs, not tickets I won't look to anymore". On
2026-12-10 the human ruled that this holds for every likely bug, those
that need no model change included, and that #177 stays only as an index
(rejected alternatives: no tracking issue at all, or drafts in issues
only), and added: "it makes sense to record this in json files and then
index in 177. Update AGENTS.md with this information. Issue 177 is
hardcoded for now."

## The Phase 0 baseline

[phase0-baseline.md](../conformance/phase0-baseline.md) records gate G0, at
the pin of the time, Mojo 1.2.0 built from source. That compiler, and the
Isabelle formalisation, both reproduce that formalisation's recorded results.
Only our counts and summaries are kept here.

## Running the reference compiler

The reference compiler runs only through the wrapper that
`scripts/install-mojo.sh DIR` prints. The script installs the pinned nightly
wheel into a virtual environment under `DIR`, outside the repository, made
afresh on every run. It refuses the install unless the wheels of the
driver, the compiler and the standard library have their pinned sha256; the
human approved them on 2026-12-14 (#1393). The third wheel holds
`std.mojoc`. Each other `mojo*` package must have the
pinned version, which the wheels' metadata pins exactly, and the wrapper
must report `Mojo 1.4.0.dev2026121305 (bc7fccf2)`. Modular's nightly index
is searched before PyPI, so no package it holds comes from PyPI.

The wheel's `mojo` otherwise takes its package root and import path from
inherited `MODULAR_*` variables, and the driver reads the first
`modular.cfg` it finds, so that it links the programs it builds against
another install's runtime, with no error. The wrapper removes every
inherited `MODULAR_*` variable and gives the driver a home with an empty
`modular.cfg`. The script fails unless a test program built through the
wrapper, under a hostile config and environment, loads only libraries from
the installed wheels.

Rejected: printing the environment for callers to set. A caller that forgets
one variable gets results from the wrong runtime.

`scripts/install-mojo.sh` runs by hand, in about 15 seconds. No hook runs
it. One workflow does: the weekly run on the newest nightly, which the
human allowed on 2026-12-17 (#1503,
[conformance-pin.md](conformance-pin.md#the-weekly-run)). No other CI job
runs it until the conformance suite needs the compiler in CI, by the
human's ruling of 2026-11-15.

How the pin moves, and what may disagree after a move, is
[conformance-pin.md](conformance-pin.md).

## The suite

The conformance suite is `tests/conformance/` (#25): Mojo programs of the
Phase 1 subset, one per file or, when generated, one per line, by area
(basics, structs, ownership, lists, arrays, references, functions as
values, and programs the compiler rejects). They are written in this
project's own terms, independently of the Isabelle formalisation's suite
([semantics.md](semantics.md#independence)). Its
[README](../../tests/conformance/README.md) says how to add a program.

Where the pinned compiler is installed,
`scripts/conformance.py record --mojo WRAPPER` saves its result beside each
program as `NAME.json`. A program that `mojo build` accepts runs and its exit
status determines success or failure. For a rejection, the runner compares
the model's `CheckError` class with the class that
`tests/conformance/diagnostics.json` assigns to the compiler's first error.
That error includes the constraint or rebind note of a failed instantiation.

On failure, the runner separates assertion diagnostics on standard output
from printed lines. When `Optional.value()` fails on an empty value (#1332),
it keeps every line before the exact final `ABORT:` diagnostic and records
the message without its location. The absolute path must end in the source
filename, followed by a positive line and column. A cached build can name
an older directory. The runner cannot distinguish this diagnostic from an
identical final line printed by a failing program for a same-named file.
The final `ABORT:` line of a negative integer power (#1331) or of
`Optional.take()` on an empty value (#1332), which names the library's
source, is read the same way.

The model prints a rejection that belongs to no declaration, such as two
free functions of one signature, a struct and a function of one name, or a
program with no `main`, as `rejected: CLASS in `, with an empty location.
The runner reads that line as a rejection of the program, not as a run it
could not read (#454).

The `conformance` hook runs `scripts/conformance.py check` in CI. It
compares the model's executable with every recorded result: how the run
ended, the lines printed, and the class of a rejection. A run-time failure's
lines are compared, but not its kind, which the compiler does not name. A
disagreement passes only when `tests/conformance/known.json` lists the
program with its decision-log entry, a compiler bug, or when
`behind.json` lists it
[since the pin moved](conformance-pin.md#programs-on-which-the-model-is-behind). The first results were recorded on
2026-11-16 (#25), with every program agreeing, and the hook no longer
passes `--allow-unrecorded`: a program with no recorded result fails it, so
a new program is recorded before it is committed.

The `conformance-test` hook classifies every recorded rejection of the
suite and of the probe sweep (#868) again with the current
`diagnostics.json` and fails when a class differs from the recorded one,
so that a change to the patterns cannot move a recorded
result to another class unnoticed. It runs whenever a recorded result or
`diagnostics.json` changes, and whenever a record of the probe sweep or
the Lean test that counts the generator's mutations changes (#868). A PR
that reclassifies a message on purpose
records the affected programs again in the same PR. The human ruled this
on 2026-11-22 (#219).

A loose pattern is searched for anywhere in the message, so a name of the
program's that holds its word, such as a `mut` parameter named
`uninitialized`, would send the message to the wrong class. Every pattern
for a message that quotes a name is therefore matched whole, with each
name a quoted `'.*'`, and placed above every loose pattern; only
recorded messages that quote no name reach the loose patterns below, and
where they need a wildcard they use `[^']*`, which cannot span a quoted
name. A name slot is `'.*'` rather than `[^']*` because a name may itself
hold a `'`: a backtick identifier, which the program writes as
`` `it's immutable` ``, or a string parameter such as `Tag["it's immutable"]`
(#351). A test of the `conformance-test` hook fails when a pattern with a
name slot, a wildcard that can match a quoted name such as `'.*'`,
`'.+'` or a bare `.*`, is not a single `^...$` with no `|` outside a
group, or sits below a loose pattern, one that is not such a single
`^...$`; and when a recorded message that quotes a name reaches a pattern
without a name slot first. The suite's
`rejected/mut_argument_named_like_other_errors` pins it. A quoted part
that a single `^...$` writes out, a quote, a word or a group of
`|`-separated words, and a quote, such as `'main'` in "module does not
contain a 'main' function" or `'(break|continue)'`, quotes no name, and
needs no name slot when every `'` of the message bounds such a part. The
human ruled this on 2026-12-10 (#844, #868); the rejected alternative was
to loosen such patterns to `'.*'`. The dead
`expected \d+ positional arguments?` pattern, which no message of the pin
matches, is gone. The human ruled this on 2026-11-22 (#271).

The loose fallbacks that #274 listed and that no recorded rejection
reached first, 19 of them, are gone too. The loose `recursiveStruct` pattern
"attempt to resolve a recursive reference to declaration" stays, since 4
recorded messages, which quote no name, reach it. A wording that the pin
has not shown records with no class unless a kept loose pattern matches
it, and a PR adds an anchored entry for it. The human ruled this on
2026-11-26 (#274).

That ruling also asked for an anchored entry for "invalid call to
'immutable': unexpected keyword argument 'uninitialized'". No class of
the model fits it, since the model does not read keyword arguments, so
such a program is outside its subset. The human ruled on 2026-12-21 that
the message gets a class of its own when it does (#1740). The loose `immutable` that had classed it
`immutablePlace`, through its callee's name, is gone, so that a name that
holds the word reaches its own anchored entry, as "use of uninitialized
value 'it's immutable'" is `uninitializedUse` and the implicit-copy
message of `Tag["it's immutable"]` is `implicitCopy` (#351). The loose
`value passed to mutable argument`, which no recorded rejection reaches,
stays outside the ruling's list.

Rejected: comparing the compiler's diagnostics word for word, since their
wording changes between releases and says nothing the class does not;
anchoring and reordering the patterns without a test; keeping the dead
pattern; keeping every fallback, since a new wording would get a class
that is wrong when the message quotes a name holding the fallback's word
(#274); keeping the loose `immutable`, which a name reaches and no
wording of the pin's does (#351); keeping `[^']*` name slots, which a name
holding `'` gets past (#351); and making `record` fail when a rejection
has no class.

### Optimization levels

A recorded result comes from the default build, at `-O3` and with
[`contract=off`](semantics-numbers.md#one-rounding-or-two), but the optimizer
can change a program's result (#235). `record` also builds each program at
`-O0` and does not record it when the outcome, the lines printed or a
rejection's first error differ from the default build's. The exception is a
program that a ruled compiler bug names: `known.json`, or the
`suite_programs` of a bug in
[compiler-bugs.json](../conformance/compiler-bugs.json), lists it under an
entry of the decision log. A bug that shows only below `-O3` is named in
`compiler-bugs.json` alone, since the model agrees with the recorded result
and `check` refuses a `known.json` entry for a program that agrees. No other
list excuses a program. It is recorded from the default build, and
`record` says that it differs. Otherwise a program that differs is a
compiler bug, which the human rules on, a program to change, or one whose
first error is an order left undefined: a body that holds two errors of
the instantiation phase, or one and a call of a function that holds
another, whose first error differs between the levels. Such a program stays
unrecorded
([semantics-error-order.md](semantics-error-order.md#when-the-optimization-level-changes-the-order)).

`scripts/conformance.py levels --mojo WRAPPER` builds every program at
`-O0`, `-O1`, `-O2` and `-O3` and with `-D ASSERT=all`, lists each program
whose result differs between them with the ruled entry that names it, and
fails when a program that no ruled compiler bug names differs. It runs
whenever the pin moves ([moving the pin](conformance-pin.md#the-move)), by hand, where
the compiler is installed, on 4 programs at a time unless `--jobs N` says
otherwise. No hook or CI job runs it, since it needs the compiler and took
35 minutes on the 740 programs of 2026-11-21. A difference in which the
compiler crashed is checked by building that program again alone, with
`levels --mojo WRAPPER PROGRAM`, before it is reported: in the one-off
sweep of #242, one build crashed under parallel load and passed when built
again. The first run found only the programs of D-0003 that read a field
never set, whose output at `-O0` is uninitialized memory, and the program
of D-0010; the program of D-0013, swept on its own after it was added,
differs too, and so do the three of D-0014, which only `-O0` rejects.

Both refuse to run unless the wrapper builds and runs a trivial program and
each program named is a file. A build that fails with no `error:` line from
the compiler, such as a crash or a wrapper that cannot start, and a build or
run that times out are never recorded and always fail the sweep, whatever
names the program: a sweep that compared nothing must not pass.

Both use `scripts/conformance_compiler.py` at every level. Like `check`,
they compare printed lines and ignore failure details, including the
assertion and empty Optional diagnostics above. A failed instantiation
can omit its constraint note and still agree. No program is skipped.
Under the ruling of 2026-11-21 (#242), if the model and compiler outputs
differ, build at `-O0` before changing the model. Stop and report if
levels disagree.

Rejected: the practice alone, and the practice with the check at recording
time but no sweep. Also rejected: a list of programs the sweep skips.

## Rejections made while parsing

Rejections the compiler makes while parsing are pinned by `#guard` tests
and have no suite program; their list, with the compiler's first errors,
is [conformance-parse-rejections.md](conformance-parse-rejections.md).

## The probe sweep

The parts of #96 change the order in which the model reports errors, and
the suite alone cannot show which programs that change moves: its
programs mostly hold one error each. The probe sweep, in `tests/sweep/`,
holds the probe programs of #96, most of them with two errors, each with
the pinned compiler's result recorded by `scripts/conformance.py record`.
`scripts/sweep.py --base MODEL --head MODEL` runs the model built from
`main` and the model built from a change on every program, and counts the
programs that agree on both, those that the change fixes, those that
disagree on both, and those that agreed on `main` and no longer do. Of
the last, a change of rejection class is allowed to a part of #96 whose PR
lists the program with the open issue of its wrong rejection
([process.md](process.md#one-issue-several-prs)); any other, such as a
run that becomes a rejection, fails the sweep. A run that times out or
cannot start counts as that build's error. A recorded rejection whose
diagnostic has no class yet (#319) agrees with any rejection that prints
the same lines. The human ruled on 2026-11-22 that the sweep is committed
as a corpus and one script (#96, Q8). Since 2026-12-17 the `probes` hook
also checks every recorded probe in CI
([the probe guard](process-rule-loop.md#the-probe-guard)).

Rejected: keeping the sweep in a session's scratchpad, which does not
last.

## The explorer

`scripts/explorer.py --mojo WRAPPER` (or `MOJO=WRAPPER`) serves a local
page, in the style of Compiler Explorer, that runs one program on the
compiler and on the model side by side (#370). The human asked for it on
2026-11-27. It shows each side's exit code, output, timings and class of
error, linked to its section of the rendered spec, and marks the
compiler's error line and column, and the model's syntax-error or
"outside the subset" line, in the editor. Its badge is the suite's
`compare`. For a suite program, whose text it recognises, it reads
`known.json` as `check` does. Its sweep compares the levels as `levels`
does. The suite's programs are its examples, each with its record and its
decision-log entry or ruled compiler bug.

The suite's runners return only a `Result`, and read a program's output
with no limit, so the explorer starts the processes itself. Its
`Result` comes from the same helpers, and its tests check that it equals
the runners' for each kind of run. The page links a token to the
declarations that `scripts/explorer-ui/tokens.json` names. Their anchors
come from the rendered HTML, and a name with no anchor is a warning at
start.

The server runs arbitrary code, on 127.0.0.1 only. Each API call needs
the session's token and the explorer's Host; a POST also needs its
Origin, and any Origin sent must be its own. The page keeps the token in
the tab's session storage. The spec, whose pages run outside scripts, is
served sandboxed on a port of its own, with no API, so that no link into
it can reach the API. Each run gets a fresh temporary directory, a
timeout, an output cap and resource limits, and a few run at once. Its
process group, its descendants and every process that carries its marker
in the environment are then killed, through pidfds. The server is a child
subreaper, so a process that leaves its run's tree is reparented to it,
and is killed and reaped after the run and every few seconds. Only a
server killed outright leaves such processes to init. A program loaded
from a link carries a warning until it is run or edited.

Its tests, `scripts/test_explorer*.py`, run as the `explorer-test` hook
and in CI. The human approved the hook on 2026-11-27 (#371).

The spec's site publishes a copy with no server, at `explorer/`
([conformance-explorer.md](conformance-explorer.md#the-published-explorer)).
