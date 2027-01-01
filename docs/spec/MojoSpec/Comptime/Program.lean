import VersoManual
import MojoGrimoire.Comptime.Program
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The program that runs: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.reader MojoGrimoire.Comptime.readerFuel
*Definition: expansion.* Expansion reads each part of a program by the rules
of this chapter and of the one on extensions of a struct.
:::

:::readable MojoGrimoire.Comptime.iterationTraits MojoGrimoire.Comptime.bracedMark MojoGrimoire.Comptime.bracesForGenerics MojoGrimoire.Comptime.usesComptime
*Definition: programs with compile-time code.* A program has compile-time
code when it declares a constant, a parameter in brackets that is more than a
type with traits as its bounds, a type with cases and parameters, a type parameter of a method, or of one
of several functions of a name, an argument of an open type or declared
`Some[K]`, a statement of compile time,
or a default value that is computed (`computedDefault`), when a struct conforms
to `Iterable`, `IterableOwned` or `Iterator`, or when it imports a question about the
build or a name of `helperNames`, whose text has such parameters, has a value
of `DType`, or names a small function or type of the library, a function of `std.bit` or `prefetch`. So does one with a trait that has a default method, an initializer or a
method whose types hold a part of `Self`, and one where two traits of a type have
a method of one name, one where a trait asks for an `__exit__` and a struct has several, and one
with braces in an argument of a generic function: `f({1, 2})` tells what the type parameter of `f` is. So does
one with an extension of a struct.
Any other program stays as it is.
:::

:::readable MojoGrimoire.Comptime.withLiteralTexts
*Definition: a parameter that is a literal.* A parameter `s: StringLiteral` in
brackets takes a string literal. Inside, it is used as a `StaticString` is.
:::

:::readable MojoGrimoire.Comptime.drain
*Rule: which function tells its error first.* The bodies that wait are read
until none is left, the function that is called last in a body before those
called earlier. So the errors that only the values known before the program runs
show come in that order: first those of `main`, then those of the function
that it calls last, with what that one calls, and so on.
:::

:::readable MojoGrimoire.Comptime.traitTypes MojoGrimoire.Comptime.plainTrait MojoGrimoire.Comptime.withAnyWriters MojoGrimoire.Comptime.requestExported MojoGrimoire.Comptime.reached MojoGrimoire.Comptime.withNamedTraits
*Definition: the program that runs.* The program that runs holds `main` and
the instances that are reached from it, by a conversion and by a `print` to a file too, then each exported function and method
and the instances that are reached from those. The structs that the traits of the program name
in their methods stay with the traits, and so does the type of the place that an assert is given. A struct has the methods that its traits
give it, besides its own (`withDefaults`). A function that writes to a parameter whose type is a type
parameter with the bound `Writer` counts the bytes of its values before it writes
them, whatever writer it is called with, as one that takes `Some[Writer]` does.
In a list of traits, a constant that combines some stands for these, and any other
constant for its value, which is an error there.
:::

:::readable MojoGrimoire.Comptime.usedMark
*Rule: errors of a default value at a call.* Some errors of a default value are
errors only of a call that uses it, such as a value that does not have the type
that the call gives its parameter (`defaultValue`). The function that holds the
first such call has the error.
:::

```pins
MojoGrimoire.Comptime.reader 13887407167445649803

MojoGrimoire.Comptime.withLiteralTexts 1249824854729444340

MojoGrimoire.Comptime.readerFuel 11490941664336606221

MojoGrimoire.Comptime.usesComptime 14750020187375696192

MojoGrimoire.Comptime.plainTrait 15904484345711342360

MojoGrimoire.Comptime.withAnyWriters 1982922369403076965

MojoGrimoire.Comptime.reached 10577322016750633199

MojoGrimoire.Comptime.requestExported 3283160401857178151

MojoGrimoire.Comptime.usedMark 12832077460282324239

MojoGrimoire.Comptime.iterationTraits 1344058461706497540

MojoGrimoire.Comptime.withNamedTraits 17832104890367800888

MojoGrimoire.Comptime.traitTypes 13708730240723291802

MojoGrimoire.Comptime.drain 5131171903337195131

MojoGrimoire.Comptime.bracedMark 5838510482997211438

MojoGrimoire.Comptime.bracesForGenerics 5307869757768834330
```
