import VersoManual
import MojoGrimoire.Comptime.Packs
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Arguments of several types: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.packTypes? MojoGrimoire.Comptime.withSlots MojoGrimoire.Comptime.slotMarkers MojoGrimoire.Comptime.withSlotMarkers MojoGrimoire.Comptime.packPlaces
*Rule: `*a: *Ts` is a parameter for each argument.* A call with $`n` arguments
for `*a` runs the function with $`n` parameters in that place. Each has the type
of its argument, which must have the bound of `*Ts`, and the convention of `*a`.
As for `*xs: X`, they are converted and copied before the other arguments:

```
def f[*Ts: Writable](x: Int, *a: *Ts, k: Int = 4):
    print(x, *a, k)

f(1, "x", True)  # Ts is String, Bool
```
:::

:::readable MojoGrimoire.Comptime.packIndex MojoGrimoire.Comptime.typeAt MojoGrimoire.Comptime.Scope.usesPacks MojoGrimoire.Comptime.Scope.packOf? MojoGrimoire.Comptime.Scope.packedAt? MojoGrimoire.Comptime.packSize?
*Rule: elements, types and their number.* `a[i]` is a place, and `Ts[i]` its type,
for an index $`i` that is known at compile time: a constant, or the variable of a
`comptime for`. An index of the running program is `valueAsType`, and one that no
argument has is `typeMismatch` in the function that the call runs. `len(a)`,
`a.__len__()`, `len(Ts)` and `Ts.length` are the number of arguments; the last two
are known at compile time. For a tuple `x: Tuple[*Ts]`, `x[i]` has the type `Ts[i]`, and
`x.Ts` are the types of its elements.
:::

:::readable MojoGrimoire.Comptime.heldBy? MojoGrimoire.Comptime.withPackNames
*Rule: all of them.* `ref b = a` names them again, and so does `var b = a^` for a
`var *a`. They are not copied (`implicitCopy`) and not assigned to
(`immutablePlace`), and there is no loop over `a` or `Ts` (`missingMethod`). This
specification does not cover `a` as an argument of a function.
:::

:::readable MojoGrimoire.Comptime.packText MojoGrimoire.Comptime.packRepr MojoGrimoire.Comptime.unwritable MojoGrimoire.Comptime.heldValues? MojoGrimoire.Comptime.callOnValues
*Rule: as text.* `print(a)` and `String(a)` write the arguments as a tuple,
`(1, x)`. `repr(a)` has their types before them,
`VariadicPack[SIMD[DType.int, 1], String](Int(1), 'x')`. The values of a parameter
`*ns: Int` in brackets are written in the same way, with the type
`ParameterList[SIMD[DType.int, 1]]` and one more pair of parentheses.
:::

:::readable MojoGrimoire.Comptime.PackTarget MojoGrimoire.Comptime.packTarget? MojoGrimoire.Comptime.spreadPacks
*Rule: `*a` in a call.* `g(*a)` gives each argument for `a` to the pack `*b` of
`g`, also among others, `g(0, *a, *a)`. `*b` must own its arguments if `*a` does,
and then the call is `g(*a^)`. A fixed parameter does not take `*a`, whatever the
number of arguments: `badUnpack`. A parameter `*b: X` of one type does not either:
`typeMismatch`. A construction with `*a` is `noMatchingInit` then. `print(*a)`,
`String(*a)` and `write(*a)` take any arguments that are `Writable` and do not
belong to the function.
:::

```pins
MojoGrimoire.Comptime.packTypes? 7870385942486944084

MojoGrimoire.Comptime.withSlots 9618431555792778437

MojoGrimoire.Comptime.slotMarkers 17911779002774763083

MojoGrimoire.Comptime.withSlotMarkers 15154039663791294632

MojoGrimoire.Comptime.packPlaces 9944511761240537822

MojoGrimoire.Comptime.packIndex 13543878798767346956

MojoGrimoire.Comptime.typeAt 17350346608324241457

MojoGrimoire.Comptime.packSize? 11037290825946849257

MojoGrimoire.Comptime.heldBy? 4328148245808155161

MojoGrimoire.Comptime.withPackNames 11315318974646358154

MojoGrimoire.Comptime.packText 1858035262437822009

MojoGrimoire.Comptime.packRepr 15627459373504453531

MojoGrimoire.Comptime.unwritable 3521384307027154788

MojoGrimoire.Comptime.heldValues? 12730931763345667507

MojoGrimoire.Comptime.callOnValues 7752159002813542737

MojoGrimoire.Comptime.PackTarget 2711161920606358020

MojoGrimoire.Comptime.packTarget? 14883660880406530832

MojoGrimoire.Comptime.spreadPacks 6242751161354671693

MojoGrimoire.Comptime.Scope.usesPacks 17285910550678051614

MojoGrimoire.Comptime.Scope.packOf? 2829779343803795059

MojoGrimoire.Comptime.Scope.packedAt? 16466279251371759506
```
