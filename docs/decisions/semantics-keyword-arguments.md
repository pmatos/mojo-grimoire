# Current decisions: keyword arguments

This page continues [semantics.md](semantics.md) with arguments given by
keyword, `f(b=1, a=2)`, and the markers `*` and `/` of a parameter list
(#1740). The rule and its probes are in
[tests/sweep/keywords](../../tests/sweep/keywords/README.md).

## Binding comes before inference

The parser keeps an argument `x=e` as a call of a name that no source can
write, `keywordArg`, so the syntax needs no form of its own. Before a call is
inferred, `MojoGrimoire.Parse.bindCalls` binds its arguments
(`MojoGrimoire.Check.bindArgs`) to the declaration it runs, chosen among
overloads if there are several. The result is a call by position with an
argument for every parameter. When the arguments do not bind, the callee
names the reason, which the checker reports once it has typed the arguments.

`Program.markers` holds the markers of each declaration, as
`Program.defaults` holds its default values.

## The order of the text and the order of the parameters

The arguments run in the order of the text, and every later step goes in the
order of the parameters. Where some argument has an effect of its own and the
two orders differ, the call keeps its arguments in the order of the text, and
the callee's name carries their turns, the index of the parameter of each
(`MojoGrimoire.Core.turnedCallee`). A lookup of such a callee gives its
parameters in the order of the arguments, and the checker, elaboration and
the interpreter take each later step by the turns. The two operands of a
reflected operator have turns too, so both use one mechanism. In every other
call the arguments stand in the order of the parameters, as in a call by
position.

A call checks the own errors of all its arguments first, as the text gives
them, then the misfits in the order of the parameters
(`MojoGrimoire.Check.misfitsInTurn`).

## What waits

A keyword in a call of the standard library, in a subscript and in square
brackets is outside the subset or a syntax error. So are a function with
default values or keyword-only parameters used as a value, a parameter `*xs`,
and a default value other than a literal.
