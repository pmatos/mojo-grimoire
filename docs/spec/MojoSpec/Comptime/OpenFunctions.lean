import VersoManual
import MojoGrimoire.Comptime.OpenFunctions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Which functions fit a function type with brackets: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.OpenSignature MojoGrimoire.Comptime.openWritten MojoGrimoire.Comptime.fitsOpen MojoGrimoire.Comptime.openSignature?
*Rule: fitting.* A function fits a function type with parameters in brackets when it has as many of them, of the same kinds,
in the same order, each with the same type, or with bounds that say the same with all that they imply, and when the rest fits as for a function
type without brackets. A result `type_of(x)` has the type of the parameter `x`. A later parameter may name an earlier one. The names, the default values and the markers do not count. Where the bound or the type of a
parameter in the brackets is itself a function type, its names count. `Movable` may be left out beside `Copyable`, which implies it. A `comptime` name
of a bound is what it stands for.

Each claim of the function must follow from the claims of the type, or hold whatever the parameters are. A type that is not
`thin` has no claims, so a function with `where w > 0` does not fit it, and one with `where True` does.
:::

:::readable MojoGrimoire.Comptime.openFunctionOf? MojoGrimoire.Comptime.openNamed? MojoGrimoire.Comptime.openMethod?
*Rule: what may be given.* A function, also one inside a function, one whose brackets give a part, and a method named by its type, `A.mul`, which takes its
receiver as the first argument. An overloaded function fits none.
:::

:::readable MojoGrimoire.Comptime.thinValue MojoGrimoire.Comptime.typedAs MojoGrimoire.Comptime.HeldAs MojoGrimoire.Comptime.heldType? MojoGrimoire.Comptime.heldAs MojoGrimoire.Comptime.heldPairs MojoGrimoire.Comptime.settledHeld
*Rule: a parameter of such a type.* For `f: def[n: Int](Int) thin -> Int`, the argument in brackets is a function that fits. Any other value is `typeMismatch`.
A constant declared with such a type holds a function that fits too, and keeps the type. So does a new name for it, `comptime h = f`, and what brackets leave of it, `f[2]`: the type stays with
the function. Given for another parameter, the function has the type of that parameter.
:::

:::readable MojoGrimoire.Comptime.openCall? MojoGrimoire.Comptime.meetsOpen
*Rule: a type that has the trait.* A closure, a `lambda` and a struct that declares the trait have it when their `__call__` fits.
:::

:::readable MojoGrimoire.Comptime.withOwnTypes
*Rule: the type says how it is called.* A call through a parameter follows the function type that bounds this parameter, and not the function given for it. This
holds for a parameter of a struct too, `Self.g[n=2](x=3)`.
:::

:::readable MojoGrimoire.Comptime.throughBounds
*Rule: what a bound tells.* The type of the function given for `F` in `def app[R: Writable, F: def[n: Int](Int) -> R](f: F)` tells `R`, where it names no parameter
in the brackets of the function.
:::

```pins
MojoGrimoire.Comptime.OpenSignature 15143199250772650038

MojoGrimoire.Comptime.openWritten 14021857836199040574

MojoGrimoire.Comptime.fitsOpen 4175825461829937841

MojoGrimoire.Comptime.openSignature? 2668955911436790277

MojoGrimoire.Comptime.openFunctionOf? 1189226400387380341

MojoGrimoire.Comptime.openNamed? 8259298284108396714

MojoGrimoire.Comptime.openMethod? 6807224600545858591

MojoGrimoire.Comptime.thinValue 16616613984133924475

MojoGrimoire.Comptime.openCall? 1478937110850503844

MojoGrimoire.Comptime.meetsOpen 14864054339567576788

MojoGrimoire.Comptime.throughBounds 10701423987933889612

MojoGrimoire.Comptime.typedAs 7448020788764273552

MojoGrimoire.Comptime.heldType? 18222813071460322181

MojoGrimoire.Comptime.HeldAs 13454649610669469055

MojoGrimoire.Comptime.heldAs 3075453393105382339

MojoGrimoire.Comptime.heldPairs 17763721219625071981

MojoGrimoire.Comptime.settledHeld 392184846890524276

MojoGrimoire.Comptime.withOwnTypes 12131940289272474298
```
