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
of this chapter.
:::

:::readable MojoGrimoire.Comptime.takesSome MojoGrimoire.Comptime.isStaticMethod MojoGrimoire.Comptime.givesMethodTypes MojoGrimoire.Comptime.iterationTraits MojoGrimoire.Comptime.unresolvedRepeat MojoGrimoire.Comptime.usesComptime
*Definition: programs with compile-time code.* A program has compile-time
code when it declares a constant, a parameter in brackets that is more than a
type with traits as its bounds, a type parameter of a static method, or of one
of several functions or methods of a name whose calls are resolved
(`resolvedName`), an argument declared `Some[K]`, a statement of compile time,
or a default value that is computed (`computedDefault`), when a call gives a
method its type parameters in brackets, as in `a.m[Int](x)`, when a struct conforms
to `Iterable`, `IterableOwned` or `Iterator`, or when it imports a question about the
build or a name of `helperNames`, whose text has such parameters, has a value
of `DType`, or names a small function or type of the library. Any other program stays as it is.
:::

:::readable MojoGrimoire.Comptime.openedParams MojoGrimoire.Comptime.openedDecls MojoGrimoire.Comptime.withOpened
*Rule: parameters that a signature leaves out.* `def f(b: Box)`, where `Box`
has parameters, is a function with parameters of its own, one for each of
`Box`, which only the argument gives. So is `def f(x: Some[K])`, with one type
parameter that `K` bounds. No call can give such a parameter in brackets.
:::

:::readable MojoGrimoire.Comptime.plainTrait MojoGrimoire.Comptime.withDefaults MojoGrimoire.Comptime.requestExported MojoGrimoire.Comptime.reached
*Definition: the program that runs.* The program that runs holds `main` and
the instances that are reached from it, then each exported function and method
and the instances that are reached from those. A struct has the methods that its traits
give it, besides its own.
:::

:::readable MojoGrimoire.Comptime.usedMark
*Rule: errors of a default value at a call.* Some errors of a default value are
errors only of a call that uses it, such as a value that does not have the type
that the call gives its parameter (`defaultValue`). The function that holds the
first such call has the error.
:::

```pins
MojoGrimoire.Comptime.reader 3891391236152894682

MojoGrimoire.Comptime.readerFuel 11490941664336606221

MojoGrimoire.Comptime.usesComptime 4084805766120679324

MojoGrimoire.Comptime.openedParams 17595254867377499391

MojoGrimoire.Comptime.takesSome 9081133294777348782

MojoGrimoire.Comptime.isStaticMethod 18039963293428795434

MojoGrimoire.Comptime.unresolvedRepeat 11449729672528833205

MojoGrimoire.Comptime.openedDecls 7991054143555436664

MojoGrimoire.Comptime.withOpened 729978143221738509

MojoGrimoire.Comptime.plainTrait 16035422874630850979

MojoGrimoire.Comptime.withDefaults 13093609428976260506

MojoGrimoire.Comptime.reached 17611890656123206083

MojoGrimoire.Comptime.requestExported 3283160401857178151

MojoGrimoire.Comptime.usedMark 12832077460282324239

MojoGrimoire.Comptime.iterationTraits 1344058461706497540

MojoGrimoire.Comptime.givesMethodTypes 10336943343630372795
```
