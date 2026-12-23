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
made. A variable of the running program has no value there.
:::

:::readable MojoGrimoire.Comptime.construct MojoGrimoire.Comptime.initParams MojoGrimoire.Comptime.firstOf MojoGrimoire.Comptime.constructOpen
*Rule: constructing a struct with parameters.* `Box[Int](1)` constructs a
value of the instance `Box[Int]`. In `Box(1)` the parameters come from the
arguments, by the first initializer that they fit. When none fits, it is
`noMatchingInit`. An initializer whose condition does not hold fits nothing, and
without brackets neither does a struct whose claim does not hold.
:::

:::readable MojoGrimoire.Comptime.candidates MojoGrimoire.Comptime.Name.mentions MojoGrimoire.Comptime.argumentCost MojoGrimoire.Comptime.costsLess MojoGrimoire.Comptime.argumentFirst MojoGrimoire.Comptime.callOpen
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

:::readable MojoGrimoire.Comptime.heldPlaceOf MojoGrimoire.Comptime.indexOf MojoGrimoire.Comptime.placeStep
*Definition: places.* A place that starts at a constant is a part of the value
made for the use. An element of a tuple needs an index known at compile time:
a literal, a constant or a parameter. A type that takes no parameters has no
brackets: `arityMismatch`.
:::

:::readable MojoGrimoire.Comptime.sizeOf
*Definition: sizes of arrays.* The size of an array may be any value of type
`Int`, and two arrays have one type when the sizes have one normal form.
:::

:::readable MojoGrimoire.Comptime.typeOrTraits? MojoGrimoire.Comptime.conforms
*Rule: the traits of a type.* `conforms_to(T, K & L)` holds when the type
`T` has the traits `K` and `L`. For a type parameter this is known only when its
bounds give the trait. Otherwise the answer is a condition that a claim or a
`comptime if` may decide. For a struct with a condition the answer is the
condition, and for a type that holds values it is that of their types
(`traitParts`).
:::

```pins
MojoGrimoire.Comptime.madeImplicitly 10188024735085308621

MojoGrimoire.Comptime.use 16836536577713785712

MojoGrimoire.Comptime.construct 17510433594016720117

MojoGrimoire.Comptime.initParams 10998478855249267369

MojoGrimoire.Comptime.firstOf 70696862025112287

MojoGrimoire.Comptime.constructOpen 4076182611061081624

MojoGrimoire.Comptime.candidates 5230888744865368244

MojoGrimoire.Comptime.Name.mentions 671269062050386370

MojoGrimoire.Comptime.callOpen 820030026891983262

MojoGrimoire.Comptime.methodOpen 17883532908904687158

MojoGrimoire.Comptime.heldPlaceOf 9519380888181032709

MojoGrimoire.Comptime.indexOf 2110815061670274996

MojoGrimoire.Comptime.placeStep 17655003789651360770

MojoGrimoire.Comptime.typeOrTraits? 15226024425554858219

MojoGrimoire.Comptime.conforms 9873553976508323624

MojoGrimoire.Comptime.argumentCost 14719018590250399318

MojoGrimoire.Comptime.costsLess 5008383706239044703

MojoGrimoire.Comptime.sizeOf 5558392393760718409

MojoGrimoire.Comptime.argumentFirst 13892905130955621002
```
