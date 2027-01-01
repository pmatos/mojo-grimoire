import VersoManual
import MojoGrimoire.Comptime.LibraryExtensions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Methods that extensions give the types of the library" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.laneName MojoGrimoire.Comptime.sizeName MojoGrimoire.Comptime.strategyOf MojoGrimoire.Comptime.vectorStrategy? MojoGrimoire.Comptime.extensionOf?
*Definition: the types that have a strategy.* A vector, a list, a `String` and a `Codepoint` have
the method `strategy`, and no other type of the library has it. The type of the elements
of a vector may be a parameter in brackets.
:::

:::readable MojoGrimoire.Comptime.receiverType? MojoGrimoire.Comptime.extensionCall?
*Rule: a call of such a method.* `T.strategy(…)` is a static method, so a value of the type may stand before
the `.` too. Where the file does not see the method, it is an error that the type has none of
this name. `Scalar.strategy(min=Int8(1))` takes the type of its elements from a bound, but
`SIMD.strategy(…)` does not say how many elements there are, and `List.strategy(…)` lacks the
type of its elements; both are errors.
:::

```pins
MojoGrimoire.Comptime.strategyOf 10794718097240545475

MojoGrimoire.Comptime.sizeName 15207447599965420737

MojoGrimoire.Comptime.laneName 13380272858910729755

MojoGrimoire.Comptime.extensionCall? 8588116787259125478

MojoGrimoire.Comptime.receiverType? 2441098562948766094

MojoGrimoire.Comptime.extensionOf? 3278281587328552027

MojoGrimoire.Comptime.vectorStrategy? 2370218846505874917
```
