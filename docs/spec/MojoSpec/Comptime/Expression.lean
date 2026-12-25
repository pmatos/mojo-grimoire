import VersoManual
import MojoGrimoire.Comptime.Expression
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Expressions of compile-time code: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.madeImplicitly MojoGrimoire.Comptime.use
*Rule: using a constant in the running program.* A use of a constant makes a
fresh value of it where it stands. Only a value of a type that is copied
implicitly is made so. For any other type, such as a list, the use is
`notMaterializable`: the program writes `materialize[N]()`, or asks for what it needs at compile
time, `comptime (len(N))`. In compile-time code a constant is used without being
made. A variable of the running program has no value there. A constant that
holds a type gives the running program the value that the name of the type is.
A number of lanes of the type `SIMDLength` makes no value of the running program
here, and a `DType` makes one of the struct `DType`.
:::

:::readable MojoGrimoire.Comptime.bracketChecks
*Rule: types in the brackets of a call.* A type there that holds values of a
struct, such as `Optional[S]`, `List[S]` or `Tuple[S, Int]`, needs what `S` holds,
before anything else of the call: an error in a field of `S` comes first. `S` alone
needs nothing.
:::

:::readable MojoGrimoire.Comptime.misfits MojoGrimoire.Comptime.checkGivenOrigins MojoGrimoire.Comptime.fitsOpened MojoGrimoire.Comptime.callOpen
*Rule: calling a function with parameters.* A call runs the instance that its
parameters name. Of several functions with one name it runs the one that fits it
best (`chosenRival`), if it takes the arguments: with `f(x: P[3, _])`, a `P[4, 5]` does
not fit. An argument of the wrong type is reported before a parameter
that has no value, and before a claim that does not hold.
A pointer whose origin is not within the one that the brackets name is `typeMismatch`.
:::

:::readable MojoGrimoire.Comptime.methodOpen
*Rule: methods with parameters.* A method may have parameters of its own, after
those of its struct: `p.m[3](x)`. It may have a condition after `where`, which is
looked at after the arguments. Among several methods of one name a call runs the
one that fits it best, the receiver being its first argument, and one whose
condition does not hold fits nothing. Two that fit equally well are `ambiguousCall`, even
if one condition says more than the other.
:::

:::readable MojoGrimoire.Comptime.partCall
*Rule: a getter or a setter with parameters in brackets.* `q[i]` runs the declaration of
`__getitem__` that fits best, and `q[i] = e` that of `__setitem__`, as a call of the method
by name does. The index and the value give the parameters. The same holds for an
attribute. When no `__setitem__` fits and the struct has no `__getitem__`, the assignment is a
`missingMethod` of the getter. An operator that stores, such as `q[i] += e`, is outside the subset here.
:::

:::readable MojoGrimoire.Comptime.unreadIndex?
*Rule: a subscript that a constant does not have.* The getter is looked for before the
value is made. So for a type that has none the subscript is `notAList`, and one with
several indices of a list is `noMatchingMethod`, though the running program
could not have the value either.
:::

:::readable MojoGrimoire.Comptime.isVariantType MojoGrimoire.Comptime.heldPlaceOf MojoGrimoire.Comptime.indexOf MojoGrimoire.Comptime.packPart? MojoGrimoire.Comptime.placeStep
*Definition: places.* A place that starts at a constant is a part of the value
made for the use. An element of a tuple needs an index known at compile time:
a literal, a constant or a parameter. The index of a variant is a type. A type
that takes no parameters has no brackets: `arityMismatch`. The name of a type or
a trait where a place is expected stays that name, and `S.m` is the method `m` of the
struct `S` as a value. The two parts of a
pack of registers are values and no places. An index that is only known when the
program runs is `valueAsType` there, and what another index gives has a type
without operations.
:::

```pins
MojoGrimoire.Comptime.madeImplicitly 10188024735085308621

MojoGrimoire.Comptime.use 11380519914983409812

MojoGrimoire.Comptime.callOpen 12901916455756562839

MojoGrimoire.Comptime.methodOpen 11097169922631093408

MojoGrimoire.Comptime.heldPlaceOf 9519380888181032709

MojoGrimoire.Comptime.indexOf 2110815061670274996

MojoGrimoire.Comptime.placeStep 10926783143930047377

MojoGrimoire.Comptime.isVariantType 10844200516059690277

MojoGrimoire.Comptime.packPart? 1733393391077709053

MojoGrimoire.Comptime.bracketChecks 17300495593147591410

MojoGrimoire.Comptime.checkGivenOrigins 1117603015099257941

MojoGrimoire.Comptime.partCall 12862360939194252060

MojoGrimoire.Comptime.fitsOpened 14379298372671211419

MojoGrimoire.Comptime.misfits 5621092272719452439

MojoGrimoire.Comptime.unreadIndex? 11004531240849918516
```
