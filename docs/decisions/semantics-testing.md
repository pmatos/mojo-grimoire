# Current decisions: test suites and measurements

This page continues [semantics.md](semantics.md) with `TestSuite` and
`assert_raises` of `std.testing` (#2053), and `keep`, `black_box`,
`clobber_memory`, `run` and `Bench` of `std.benchmark` (#2055). The rules and
their probes are in
[tests/sweep/test-suites](../../tests/sweep/test-suites/README.md),
[tests/sweep/hold-back](../../tests/sweep/hold-back/README.md) and
[tests/sweep/benchmark](../../tests/sweep/benchmark/README.md).

## Texts in the language

Each name is declared by a text in the language itself
(`MojoGrimoire.Parse.helperSources`), which `withBuildSources` adds to a
program that imports it, as it does for
[questions about the build](semantics-build.md). So the order of the tests,
what dies when, and which errors a program can catch follow from the rules for
ordinary code. Nothing after the parser knows about suites.

## Names of functions

A suite writes the names of its tests, and a value of a function type has no
name. The parser therefore rewrites the tokens of a file that imports
`TestSuite` (`MojoGrimoire.Parse.suiteTokens`): `s.test[f]()` passes the name
too, and each `discover_tests[…]` becomes a method of its own, whose text lists
the tests. The list is made when the functions of the file are known, so the
signature of each can be looked at.

Rejected: a function of the model that gives the name of a function value. It
would be a new expression in every phase, for one library type. If reflection
on function names (#1946) lands, it can replace the rewriting of `test` and
`skip`, but not that of `__functions_in_module()`, a tuple whose elements have
different types.

## Time and place

A report has the path of the file and the time of each test, and no two runs
agree on the times. The model writes `?` for the path, as the asserts do, and
lets each test take one microsecond, the least that a report can show. The
probes take both out of a report before they print it.

How often `run` and `Bench` call a function depends on the times that they
measure. In the model a call takes a tenth of a millisecond, for which the text
sleeps (`MojoGrimoire.Parse.benchmarkSources`). It cannot take no time: a run
with a least time would never end. It cannot take much more either, since the
probes make up to 5000 calls in less than a second. A plain `run(f)`, which
goes on for up to a minute on a machine, makes 68,886 calls, which take the
model some seconds.

## What waits

- `bench_function` of a closure that owns what it captured, without a
  `Bencher`, and `Bencher.iter` in a function that cannot raise: a choice
  between two bounds that differ in `raises` (#1917).
- A suite that is neither run nor abandoned is accepted. The compiler rejects
  it (`missingExplicitDestruction`), which needs types that do not die by
  themselves.
- `assert_raises[E]()`, `error=` and `check=`, and tests that raise a type of
  their own, need typed errors (#1918).
- A test that is a static method, and `location=`.
- `keep` and `black_box` run at compile time here. The compiler cannot
  evaluate them.
