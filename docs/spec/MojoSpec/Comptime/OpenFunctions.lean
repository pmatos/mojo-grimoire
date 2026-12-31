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
type without brackets. A later parameter may name an earlier one. The names, the default values and the markers do not count. Where the bound or the type of a
parameter in the brackets is itself a function type, its names count. `Movable` may be left out beside `Copyable`, which implies it. A function with a bound
that a `comptime` name stands for fits no type.

For a `thin` type, each claim of the function must follow from the claims of the type. A trait forgets the claims of the function.
:::

:::readable MojoGrimoire.Comptime.openFunctionOf? MojoGrimoire.Comptime.openNamed? MojoGrimoire.Comptime.openMethod?
*Rule: what may be given.* A function, also one inside a function, one whose brackets give a part, and a method named by its type, `A.mul`, which takes its
receiver as the first argument. An overloaded function fits none.
:::

:::readable MojoGrimoire.Comptime.thinValue MojoGrimoire.Comptime.typedAs MojoGrimoire.Comptime.heldType?
*Rule: a parameter of such a type.* For `f: def[n: Int](Int) thin -> Int`, the argument in brackets is a function that fits. Any other value is `typeMismatch`.
A constant declared with such a type holds a function that fits too, and keeps the type. Given for another parameter it is that function.
:::

:::readable MojoGrimoire.Comptime.openCall? MojoGrimoire.Comptime.meetsOpen
*Rule: a type that has the trait.* A closure, a `lambda` and a struct that declares the trait have it when their `__call__` fits.
:::

:::readable MojoGrimoire.Comptime.calledByType
*Rule: the type says how it is called.* A call through a parameter follows the function type that bounds this parameter, and not the function given for it.
:::

:::readable MojoGrimoire.Comptime.throughBounds
*Rule: what a bound tells.* The type of the function given for `F` in `def app[R: Writable, F: def[n: Int](Int) -> R](f: F)` tells `R`, where it names no parameter
in the brackets of the function.
:::

```pins
MojoGrimoire.Comptime.OpenSignature 15143199250772650038

MojoGrimoire.Comptime.openWritten 5806945168842151028

MojoGrimoire.Comptime.fitsOpen 5611637794645861413

MojoGrimoire.Comptime.openSignature? 2668955911436790277

MojoGrimoire.Comptime.openFunctionOf? 1189226400387380341

MojoGrimoire.Comptime.openNamed? 8259298284108396714

MojoGrimoire.Comptime.openMethod? 6807224600545858591

MojoGrimoire.Comptime.thinValue 9431262744461867933

MojoGrimoire.Comptime.openCall? 1478937110850503844

MojoGrimoire.Comptime.meetsOpen 8011931485679049991

MojoGrimoire.Comptime.calledByType 5812306595006472089

MojoGrimoire.Comptime.throughBounds 10701423987933889612

MojoGrimoire.Comptime.typedAs 7448020788764273552

MojoGrimoire.Comptime.heldType? 5348615958390725282
```
