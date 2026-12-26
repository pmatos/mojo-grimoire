import VersoManual
import MojoGrimoire.Comptime.HeldArguments
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Arguments of a type that a trait fixes: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.passedType MojoGrimoire.Comptime.parameterName? MojoGrimoire.Comptime.namesGiven
*Definition: the type that a call asks for.* It is the written type of the parameter with the
names that the call gives the parameters in brackets, as `List[X.E]` for `h[X](n)`. A type parameter
that is the whole type of an argument is given by that argument.
:::

:::readable MojoGrimoire.Comptime.holdsHere MojoGrimoire.Comptime.mayHold MojoGrimoire.Comptime.refused? MojoGrimoire.Comptime.refuseCall
*Rule: a `List[Int]` is no `List[T.E]`.* With `comptime E = Int` in a trait, neither is passed for
the other, and no list literal for a `List[T.E]`: `typeMismatch`. An `Optional` is the same. Where several
functions have the name and none fits, it is `noMatchingInit`, and for a method `noMatchingMethod`.
:::

:::readable MojoGrimoire.Comptime.refuseFields
*Rule: a literal for a field of the type `T.E`.* The initializer that `@fieldwise_init` makes takes
no literal of a number for it: `noMatchingInit`. One that the struct writes takes it.
:::

:::readable MojoGrimoire.Comptime.callParts MojoGrimoire.Comptime.refuseUses
*Definition: where the rules hold.* They hold in generic code, for each call of a function, a method or a
struct, by place or by name. In code with the struct known, `T.E` is its `E`.
:::

```pins

MojoGrimoire.Comptime.passedType 17821388766493186861

MojoGrimoire.Comptime.parameterName? 12949200440673158441

MojoGrimoire.Comptime.namesGiven 12331502083419929408

MojoGrimoire.Comptime.holdsHere 17943573858015052745

MojoGrimoire.Comptime.mayHold 2460772496334696858

MojoGrimoire.Comptime.refused? 3298866701166543248

MojoGrimoire.Comptime.refuseCall 15673745158967727130

MojoGrimoire.Comptime.refuseFields 6582840573148733325

MojoGrimoire.Comptime.callParts 11627826651300654763

MojoGrimoire.Comptime.refuseUses 7503106204736225829
```
