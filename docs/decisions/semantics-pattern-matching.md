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

## Error classes

Four are new: `invalidPattern`, `invalidCase`, `caseWithoutType` and
`guardFallsThrough` (see
[the classes](conformance-classes.md#patterns-and-types-with-cases)).

## What waits

- A `match` on a type, `.c` for a member of the subject's type that is no case,
  and a list pattern on a number.
- A struct pattern left of an assignment or in a `for`.
- A literal compared by a program's own `__eq__` with a parameter of a
  literal's type. How often it is called waits for the bug above.
- A type, or a union's case without its call, used as a value.
- A list pattern on a program's own type takes the elements after all tests,
  where the compiler takes each when its test is reached.
