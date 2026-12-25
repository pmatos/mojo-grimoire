# Current decisions: pattern matching

This page continues [semantics.md](semantics.md) with `match`, `if case`,
`while case`, `guard`, and the types `enum` and `union` (#1810). The rule and
its probes are in [tests/sweep/match](../../tests/sweep/match/README.md) and
the three folders that it names. The spec has them in the chapter "Pattern
matching".

## A match is made of ordinary statements

The rule says what a `match` does by means that the model has: tests,
references to a part, copies, moves and an order. So inference rewrites each
such statement to ordinary ones (`MojoGrimoire.Parse.Matching`). The tests
become `if` statements, a bare name becomes a `ref` to the part, `var a` a
variable, and an owned value that a case takes apart is unpacked by moves. The
checks, elaboration and the interpreter then see little that is new.

The rewriting is part of inference because it needs the subject's type, for
the parts and for coverage, and because the names' types are needed to infer
the bodies. A core statement `match` with its patterns was the alternative. It
would have repeated in each later pass what the statements already have there,
the deaths of variables most of all.

## A jump from a failed case to the next

Two cases that do not share a test, or an `if` that is false after names were
bound, go on with the cases below. An `else` cannot say this without a copy of
those cases, and copies grow with each case. The core language has a third
exit beside `break` and `continue` for it, the failure of a case: the case is
the first block of an `if` of a private condition, and the cases after it the
second (`MojoGrimoire.Core.casesHead`). No program can write this. The
destruction rule needed no other change, since the exit is one more way that
leaves a block.

## A type with cases is a struct

An `enum` is a struct with the number of its case. A `union` has besides, for
each case that holds values, a place that holds none or one, as an `Optional`
does. `Program.cases` lists these types and their cases, for printing, for
errors and for coverage. The values and the interpreter needed nothing new.

The parser keeps what a declaration writes that no case can hold, a name, a
default, a `var` or a value, in the body of the function that makes the case, and
`MojoGrimoire.Parse.CaseErrors` finds the first error there. So the program can
still be printed, and the order of the errors stands in one module. The room that
`@align` leaves in a type is an error of instantiation: only a function that runs
meets it.

A name that may not change its part is a `ref` through a private function that
gives the reference on without the right to change it. A variable of a tuple
that a case takes apart has a hidden name with a mark, since the parts that no
name takes die at another time than after an unpacking.

## Shared tests decide deaths only

Neighbouring cases that test the same part share one test. The answer is the
same without it, but the points at which variables die are not, so the
model builds the tree of tests as the rule says
(`MojoGrimoire.Parse.MatchTree`). It tests in the order of the text where the
compiler goes by the spelling of the literals, since that is a likely bug
([record](../conformance/compiler-bugs/issue-1810-literal-order.json)).

## Patterns of compile-time code

A pattern of `comptime match` means what it means in a `match` (probed). One that
compares becomes a condition of `comptime if` before the pass for
[compile-time code](semantics-compile-time.md) runs. One that looks inside the
constant, for what a case holds, a struct or a list, becomes a question that
the pass answers with a `match` of its own: a hidden function that matches the
constant, or gives the value that a name stands for. So there is one meaning of
patterns, and compile-time code borrows it. The check of a declaration puts the
same `match` beside the statement, which finds every error of the pattern, and
asks the coverage rule of `match` with the type that the constant has there.
The other way, a second reading of patterns for constants, would repeat the
rules for types, coverage and errors.

## A pattern reads what a getter makes

An element of a program's own sequence is a new value, and the program sees when
its getter runs. So the analysis of a pattern
(`MojoGrimoire.Parse.PatternReads`) puts a *reading* among the tests: it declares
a hidden variable where a test or a name first needs the element. All that
follows from this, the deaths in a failed case and the second reading in the other
side of `|`, is what the rules for variables say. Places are looked at where they
are, as before.

## Members of the expected type and types as subjects

`.c` for a constant of the expected type stands for `T.c`, and only inference
knows `T`. Constants are the work of the pass for compile-time code, which runs
before inference. So that pass asks: it numbers the members of a statement, reads
its head, lets inference tell the types, and then reads the statement again with
`T.c` in their place (`MojoGrimoire.Comptime.ExpectedMembers`). Inference could
have looked constants up itself, but it would have repeated how they are computed.
Braces with names, `{x=1, y=2}`, use the same question: they become a call of `T`,
which a call by name then binds as any other (`MojoGrimoire.Parse.NamedBraces`).
Nested ones are asked again after those around them.

A `match` whose subject turns out to be a type is a chain of `comptime if`
(`MojoGrimoire.Comptime.typeChain`), since a type is no value of a running
program. A program with either form goes through the pass even when no `comptime`
stands in it (`MojoGrimoire.Parse.PatternLines`).

## Error classes

Four are new: `invalidPattern`, `invalidCase`, `caseWithoutType` and
`guardFallsThrough` (see
[the classes](conformance-classes.md#patterns-and-types-with-cases)).

## What waits

The `behind.json` of each folder names the issue that a program waits for. Most
only get another class, as two errors are reported in another order (#1595).

## A wrong target becomes the statements that fail

A target may be any expression, and whether one finds a place needs its type.
So the parser keeps the expression, with a mark where a `var` or `ref` makes a call
in it wait for the value, and inference puts in the place of an assignment that
finds none the statements that read the value and the target in the order of the
errors, then a declaration that fails (`MojoGrimoire.Parse.WrongTargets`). The
checker needs no rule for it.
