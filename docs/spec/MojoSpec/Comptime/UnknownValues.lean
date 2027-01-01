import VersoManual
import MojoGrimoire.Comptime.UnknownValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Values that are not known" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.unknownValue
*Definition: a value that is not known.* In code whose parameters have no values, an
expression is computed no further than its normal form. Its type is found, and any
error in it is an error of the declaration. A function with a `ref` parameter stays the
name of that function. While a call chooses among several declarations, the name of a function that is
no value of the type expected leaves the call to another declaration.
:::

:::readable MojoGrimoire.Comptime.lackedType
*Rule: a member that is no type.* Where a type stands, `Self.m` with a method `m` of the struct is a value and no type,
and any other name that the struct lacks is an unknown attribute.
:::

:::readable MojoGrimoire.Comptime.chosenCall MojoGrimoire.Comptime.chosenCalls MojoGrimoire.Comptime.literalPart MojoGrimoire.Comptime.holdsWhole MojoGrimoire.Comptime.wholeFloat
*Rule: the arguments of a value in brackets.* A value that an initializer makes stands in its normal form
as a call of the initializer that is chosen, with all its arguments: each one converted to the type of its
parameter, and each default where none is given. So when `C(a, b=0)` is that initializer, `P[C(1)]`,
`P[C(1, 0)]` and `P[C(1, b=0)]` are one type. An integer literal that becomes a float is another value
than a float literal, so `P[C(2)]` and `P[C(2.0)]` are two types where `a` is a `Float64`. The same holds
of the elements of a list literal.
:::

:::readable MojoGrimoire.Comptime.initDefaults MojoGrimoire.Comptime.runsFunction MojoGrimoire.Comptime.writtenValue
*Rule: a default value in brackets.* An argument that is left out is the default value, computed as a constant
is: with `b: Int = K` and `K` equal to 7, `P[C(1)]` is `P[C(1, 7)]`. A literal, `None`, a bound
such as `Int.MAX`, what an operator makes of these, and an `Optional` that holds one are the same value there as in
an argument: with `b: Optional[Int] = None`, `P[C(1)]` is `P[C(1, None)]`. `Optional[Int]()` is another value than `None`. A default value that runs a
function of the program is only equal to itself: with `b: Int = f()`, `P[C(1)]` is `P[C(1)]`, but not
`P[C(1, 7)]`, whatever `f` gives.
:::

:::readable MojoGrimoire.Comptime.withInitsOf MojoGrimoire.Comptime.withSourceInits MojoGrimoire.Comptime.readTypes MojoGrimoire.Comptime.withDefaultCallees
*Definition: the initializers in brackets.* The type `P[C(1)]` is the same wherever it stands: as the type of a
field, of a parameter or of a result, before the declaration of `C` or after it. So its value is read
with the initializers of `C` as the program writes them, and with those that their default values call, not
with what is declared of `C` at that place.
:::

```pins
MojoGrimoire.Comptime.lackedType 9729508475088059922
MojoGrimoire.Comptime.chosenCall 10802977233541945070

MojoGrimoire.Comptime.chosenCalls 12683474861354878628

MojoGrimoire.Comptime.literalPart 13753103293021489310

MojoGrimoire.Comptime.holdsWhole 17603271140926177415

MojoGrimoire.Comptime.wholeFloat 15305082331072311116

MojoGrimoire.Comptime.initDefaults 16560708187076488184

MojoGrimoire.Comptime.runsFunction 8221565308039494454

MojoGrimoire.Comptime.withInitsOf 13117491802417789999

MojoGrimoire.Comptime.withSourceInits 11244311709911282377

MojoGrimoire.Comptime.readTypes 10189062165626735561

MojoGrimoire.Comptime.withDefaultCallees 6699732927883056240

MojoGrimoire.Comptime.unknownValue 708607569394484861

MojoGrimoire.Comptime.writtenValue 17724642669351015563
```
