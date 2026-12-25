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

## The standard library

The model has no declarations of the library, so `MojoGrimoire.Check.LibraryNames`
lists the names of its parameters, each found by a probe. The bound call is the
positional one the model already had. A name the list lacks, and arguments
whose effects are out of the order of the parameters, stay outside the subset.

`print` and `String` evaluate `sep` and `end` among their values, in the order
of the text. Their arguments keep that order, after a first one that says
which are which (`MojoGrimoire.Core.TextLayout`), so that no other step of the
model tells them from values. `print` takes a String there, while `String`
takes only a literal, though the library converts both elsewhere. With `end`
a `print` need not end a line, so a run holds the texts printed and splits
them into lines when it ends.

## Subscripts

`s[i, j]` and `s[j=1, i=2]` hold all their indices as one, `indices`, until they
are bound (`MojoGrimoire.Parse.Subscripts`). One index that fills the one
parameter of the getter leaves a plain subscript, a place as before. Any
other becomes the call of the getter or the setter, and the getter's is late
under the same rule as for one index (#191). As a place, such as in
`s[i, j].f`, it is outside the subset, and so are `s[i, j] op= v` with an index
that has an effect and a late read whose indices have turns.

## Function types

A function type holds a name for each parameter, and the name also says how the
parameter takes an argument and its default value (`MojoGrimoire.Core.Formal`),
so `Ty` needs no new part, and two types that differ in a marker or a default
value are two types. A parameter with neither keeps its plain name. Conversion
compares the names only where one of the two is keyword-only
(`MojoGrimoire.Core.keywordsAgree`). A type holds only integer and Boolean
literals as default values. Other [default values](semantics-default-values.md)
of a function are computed when the program is compiled.

## Type arguments

`f[U=Bool](…)` names an instance of `f`, like `f[Int, Bool](…)`, once
`MojoGrimoire.Check.bindTypeArgs` has put its type arguments in the order of
the type parameters. `_` stands for one that the call's arguments give, and an
argument that starts with `?` for the reason why they do not bind, which the
checker reports after the errors of the arguments in parentheses.

## Names in backticks

The lexer reads `` `a` `` as `a`. A reserved word keeps its backticks in its
name, so that the parser takes it for no keyword. A word that has a meaning only
by its place, such as `mut`, keeps that meaning in backticks, as in Mojo.

A name may hold any characters there. The model makes up names with characters that no plain
name has, such as `f*2` for a copy of `f`, so an ASCII character of that kind is stored
as another one, moved to a private range of Unicode (`Core.Name.hidden`), and moved back where
a value's text shows the name (`Core.Name.shown`).

## What waits

A parameter `*xs` is not supported, nor is a type argument written in a call of a method.
