# Current decisions: test suites and measurements

This page continues [semantics.md](semantics.md) with `TestSuite` and
`assert_raises` of `std.testing` (#2053), and `keep`, `black_box`,
`clobber_memory`, `run` and `Bench` of `std.benchmark` (#2055), and the property
tests of `std.testing.prop` (#2508). The rules and their probes are in
[tests/sweep/test-suites](../../tests/sweep/test-suites/README.md),
[tests/sweep/hold-back](../../tests/sweep/hold-back/README.md),
[tests/sweep/benchmark](../../tests/sweep/benchmark/README.md) and
[tests/sweep/property-tests](../../tests/sweep/property-tests/README.md).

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
the tests. Anywhere else `__functions_in_module()` is the tuple of these
functions. The list is made when the functions of the file are known, so the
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

## Instructions of the machine

`keep` and `black_box` do nothing that a program can see, but compile-time code
cannot run them, and the compiler rejects a constant that reaches one. Their
texts call an empty function for the instruction, which ends a computation of
compile time that reaches it (`MojoGrimoire.Comptime.withoutHeld`).

## Property tests

An `Rng` holds nothing: it draws from the shared generator of `std.random`. So
the texts of `MojoGrimoire.Parse.PropertySource` use the functions of
`std.random`, and nothing of the draws is modelled twice. The names that a program can
import end in `_` in these texts and lose it when it imports them. The others get
names that no program writes (`MojoGrimoire.Parse.unwrittenName`), so that
the program can have them for itself. The parameters in brackets of the texts keep plain names, such as `T`:
these hide what the program declares under them, as in any declaration
(`MojoGrimoire.Comptime.isParamOf`).

`Int8.strategy(…)` is a method of an extension of the library. Which file sees it
depends on what the file has needed before, by the rule of
[property-tests-names](../../tests/sweep/property-tests-names/README.md). The
renaming of a program of several files goes through its names in that order
(`MojoGrimoire.Parse.ShownExtensions`). It cannot know the type before the `.`, so
it writes what the call sees into the name of the method.
`MojoGrimoire.Comptime.extensionCall?` knows the type, and turns the call
into one of a function of the texts. A program of one file keeps its own
tokens and names: only its calls `.strategy(…)` are marked in this way
(`MojoGrimoire.Parse.shownTokens?`). It is joined like several files only if it also
declares a name of `MojoGrimoire.Core.strategyTypes`: `_SIMDStrategy`, `_ListStrategy` or
`_StringStrategy` (`MojoGrimoire.Driver.importsFiles`). A `Strategy` of its own changes nothing here.

This is a mechanism for four types of the library alone. `__extension` is in the model too
([extensions](semantics-extensions.md)), with a list of its own for what a file sees
(`MojoGrimoire.Parse.LinkState.sees`), and the two do not touch each other
(`MojoGrimoire.Parse.aside`). To declare these methods with it, a module of the library must first count as
a file, since a module passes on what it has gained. Remove `MojoGrimoire.Comptime.LibraryExtensions` then.

## What waits

- A test that is a static method (`ts_staticm`), and `location=`
  (`ts_location`).
