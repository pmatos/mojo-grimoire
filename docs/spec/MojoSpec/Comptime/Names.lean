import VersoManual
import MojoGrimoire.Comptime.Names
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Looking a name up: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.Reader
*Definition: the parts of expansion.* Reading an expression, a place, a type
and a block gives what stands for each in the program without compile-time
code. Reading an expression at compile time gives what it means.
:::

:::readable MojoGrimoire.Comptime.sourceStruct? MojoGrimoire.Comptime.signature? MojoGrimoire.Comptime.declScope MojoGrimoire.Comptime.constMeanings MojoGrimoire.Comptime.constantOf MojoGrimoire.Comptime.promised
*Definition: constants and their declarations.* A constant belongs to the
file, to a struct or a trait, or to a block. `comptime a, b = e` declares one
for each part of `e`. A constant that a trait declares without a value is known
of a type parameter with that trait only by its type or its bounds.
:::

:::readable MojoGrimoire.Comptime.force MojoGrimoire.Comptime.forceOf
*Rule: a constant is computed when it is used.* It is computed at most once
for each set of values of the parameters around it, in the scope of its own
declaration. A constant that nothing uses is checked, but not computed. One
that needs its own value is `recursiveStruct`, and so is a constant with
parameters, or of a struct with parameters, that needs itself with other ones,
as in `comptime F[n: Int] = n * F[n - 1]`. A constant may call a function whose
body needs the constant again.
:::

:::readable MojoGrimoire.Comptime.memberOf MojoGrimoire.Comptime.isMemberName
*Rule: members of types.* In a struct, `Self.k` is the parameter or the
constant `k` of the struct. `P[3].k` is that of the type `P[3]`, and `p.k` that
of the type of the value `p`. A constant that a trait gives a value belongs to
every struct with the trait that gives none of its own.
:::

:::readable MojoGrimoire.Comptime.unknownIn MojoGrimoire.Comptime.notType
*Rule: no type where a type is expected.* What stands in the place of a type and
is none is `typeMismatch`, but a name that nothing declares is
`unknownVariable`.
:::

:::readable MojoGrimoire.Comptime.typeOf MojoGrimoire.Comptime.preludeType? MojoGrimoire.Comptime.dynamicError
*Definition: variables in compile-time code.* A variable of the running
program has no value at compile time, so using one there is `valueAsType`, or
the error of its type. The name of a type of the prelude, such as `Int` or
`NoneType`, names that type there too.
:::

:::readable MojoGrimoire.Comptime.declares
*Definition: declared names.* A struct or a function that stands for one with
arguments, such as `B[X]`, is not one that the program declares: its body is
checked where the program writes it.
:::

:::readable MojoGrimoire.Comptime.traitMethodMarkers
*Rule: markers in a trait.* The markers `/` and `*` of a trait's method hold for a
call through a type parameter that has the trait.
:::

```pins
MojoGrimoire.Comptime.Reader 5288690669486932734

MojoGrimoire.Comptime.sourceStruct? 9385721607632723159

MojoGrimoire.Comptime.signature? 11374485088318994690

MojoGrimoire.Comptime.declScope 9991891437438598929

MojoGrimoire.Comptime.constMeanings 12430836975494899880

MojoGrimoire.Comptime.constantOf 15713614287339604202

MojoGrimoire.Comptime.promised 12231161122837599063

MojoGrimoire.Comptime.force 11277846040361409525

MojoGrimoire.Comptime.memberOf 7209269443240763368

MojoGrimoire.Comptime.isMemberName 3036078977370244805

MojoGrimoire.Comptime.unknownIn 4915507254868261332

MojoGrimoire.Comptime.notType 4832535411254205808

MojoGrimoire.Comptime.typeOf 12589794044818846812

MojoGrimoire.Comptime.preludeType? 9585822423802630004

MojoGrimoire.Comptime.dynamicError 12617692517360173433

MojoGrimoire.Comptime.declares 9415589110117009174

MojoGrimoire.Comptime.traitMethodMarkers 15020463230487789387

MojoGrimoire.Comptime.forceOf 16306838797011824692
```
