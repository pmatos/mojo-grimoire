# Current decisions: default values of parameters

This page continues [semantics.md](semantics.md) with default values that are
not literals, `def f(a: S = S(3))`, and those that a trait declares (#1689).
The rule and its probes are in
[tests/sweep/defaults](../../tests/sweep/defaults/README.md).

## A default value is a constant

By the rule, leaving out an argument is naming a constant with the default's
expression. So the model computes a default value as it computes a constant.
A program that has one that is no literal goes through
`MojoGrimoire.Comptime.expand`, which puts the expression of the value in
`Program.defaults`. After it, every default value is a literal or an expression
that only makes a value, and [binding](semantics-keyword-arguments.md) writes
it into the call as before. The alternative, to keep the expression and to
evaluate it in each call, would run its effects at the wrong time and as often
as the call.

A program whose default values are all literals of the type of their
parameter does not go through `expand`. Every default value that a trait
declares does, since it has a value in each type.

## A constant is told by its mark

A call makes its constants and its default values last, after the conversions
of the other arguments. Conversions are found by inference, long after
`expand`, so a constant must still be known as one there. A value of a struct
with a destructor is made by an initializer with a first argument of a type
that no program can name (`MojoGrimoire.Core.madeMark`), and that tells it
from a construction that the program writes. For other values the order shows
nowhere.

## Traits

A call through a type parameter takes the default values of the trait. The
program that runs has no type parameter left, so the pass that checks each
declaration once notes which method calls have a receiver of such a type, by
the body and the text of the call, and the second pass gives these calls the
trait's values as arguments
(`MojoGrimoire.Comptime.withTraitValues`).

## Errors

An error of a default value is the declaration's, called or not. Where the
type of the parameter is a type parameter, `a: X = 5`, whether the value fits is
known only for a type, so the error is the call's, and only of one that uses
the value. The classes are those of compile-time code: `valueAsType` for a
parameter or a variable in the expression, and `raisingCall`. A default value of
a `mut` or `out` parameter, and a parameter without one after one that has it,
are syntax errors.

## What waits

- A function whose default value is no literal, used as a value: the
  function's type would hold the value in its text
  ([function types](semantics-keyword-arguments.md#function-types)).
- `s[i]` where the getter or the setter gives a second index a default value.
- `X()` where a bound of `X` is `Defaultable` or a trait with an initializer,
  and the initializer that `Defaultable` gives a struct.
- Values of types that the model lacks, such as `Counter` and string views, a
  dictionary, a set or a variant that holds a struct of the program, and default values of nested functions and lambdas.
