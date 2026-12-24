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
made. A variable of the running program has no value there. A number
of lanes of the type `SIMDLength` and a `DType` make no values of the running
program here.
:::

:::readable MojoGrimoire.Comptime.construct MojoGrimoire.Comptime.initParams MojoGrimoire.Comptime.firstOf MojoGrimoire.Comptime.constructOpen
*Rule: constructing a struct with parameters.* `Box[Int](1)` constructs a
value of the instance `Box[Int]`. In `Box(1)` the parameters come from the
arguments, by the first initializer that they fit. When none fits, it is
`noMatchingInit`. An initializer whose condition does not hold fits nothing, and
without brackets neither does a struct whose claim does not hold. The type of an
array is constructed by its own constructors. A pointer's type takes an address,
given by name.
:::

:::readable MojoGrimoire.Comptime.bracketChecks
*Rule: types in the brackets of a call.* A type there that holds values of a
struct, such as `Optional[S]`, `List[S]` or `Tuple[S, Int]`, needs what `S` holds,
before anything else of the call: an error in a field of `S` comes first. `S` alone
needs nothing.
:::

:::readable MojoGrimoire.Comptime.candidates MojoGrimoire.Comptime.argumentCost MojoGrimoire.Comptime.costsLess MojoGrimoire.Comptime.callOpen
*Rule: calling a function with parameters.* A call runs the instance that its
parameters name. Of several functions with one name whose parameters and claims
fit, it runs the one that converts the fewest arguments, then the one whose
parameters cost the arguments the least, then the one with the fewest
parameters. A `var` parameter costs a variable more than a temporary, and a
parameter with an open type or a `ref` one costs a temporary more. It is
`ambiguousCall` when two with the same parameters fit. An argument of the wrong type is reported before a parameter
that has no value, and before a claim that does not hold.
:::

:::readable MojoGrimoire.Comptime.methodOpen
*Rule: methods with parameters.* A method may have parameters of its own, after
those of its struct: `p.m[3](x)`. It may have a condition after `where`, which is
looked at after the arguments. Of methods that differ in their conditions alone,
the one whose condition holds is called. Two that hold are `ambiguousCall`, even
if one condition says more than the other, and none is `noMatchingMethod`.
:::

:::readable MojoGrimoire.Comptime.isVariantType MojoGrimoire.Comptime.heldPlaceOf MojoGrimoire.Comptime.indexOf MojoGrimoire.Comptime.packPart? MojoGrimoire.Comptime.placeStep
*Definition: places.* A place that starts at a constant is a part of the value
made for the use. An element of a tuple needs an index known at compile time:
a literal, a constant or a parameter. The index of a variant is a type. A type
that takes no parameters has no brackets: `arityMismatch`. The two parts of a
pack of registers are values and no places. An index that is only known when the
program runs is `valueAsType` there, and what another index gives has a type
without operations.
:::

```pins
MojoGrimoire.Comptime.madeImplicitly 10188024735085308621

MojoGrimoire.Comptime.use 7469734394593941149

MojoGrimoire.Comptime.construct 2833734507214985095

MojoGrimoire.Comptime.initParams 10998478855249267369

MojoGrimoire.Comptime.firstOf 70696862025112287

MojoGrimoire.Comptime.constructOpen 9561430320398944547

MojoGrimoire.Comptime.candidates 5230888744865368244

MojoGrimoire.Comptime.callOpen 6596721456632151090

MojoGrimoire.Comptime.methodOpen 15138867822274926153

MojoGrimoire.Comptime.heldPlaceOf 9519380888181032709

MojoGrimoire.Comptime.indexOf 2110815061670274996

MojoGrimoire.Comptime.placeStep 7331594983943356312

MojoGrimoire.Comptime.argumentCost 14719018590250399318

MojoGrimoire.Comptime.costsLess 5008383706239044703

MojoGrimoire.Comptime.isVariantType 10844200516059690277

MojoGrimoire.Comptime.packPart? 6904161315019586224

MojoGrimoire.Comptime.bracketChecks 17300495593147591410
```
