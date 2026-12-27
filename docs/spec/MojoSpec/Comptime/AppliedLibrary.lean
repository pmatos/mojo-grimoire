import VersoManual
import MojoGrimoire.Comptime.AppliedLibrary
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Library types with their arguments" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.collectionMethod MojoGrimoire.Comptime.mayHaveMember MojoGrimoire.Comptime.uncomputedMember MojoGrimoire.Comptime.needsArguments MojoGrimoire.Comptime.appliedMember? MojoGrimoire.Comptime.appliedLibrary MojoGrimoire.Comptime.unboundFunctions
*Rule: a library type with its arguments.* The size in `Array[Int, n]`,
`StaticTuple[Int, n]`, `IndexList[n]` and `BitSet[n]` is a constant of the type `Int`. A
member after the arguments is read from the type that they give: `List[Int].T` is
`Int`, and `List[Optional[Int]].T.T` is `Int` too. Without arguments a parameter has no
value, so `List.T` is `arityMismatch`. A name that the type does not have is `unknownAttribute`, and
a method or another member that has no value here is outside the subset. A method of a
collection may be called on the type, `Dict[Int, Int].fromkeys(xs, 1)`. A method of a list, of
an array or of another of these types is a value, as in `var f = List[Int].append`, and a field named on such a type is an error.
The parameters of a function of `std.math` follow from its arguments, so `sqrt[1]` is
`arityMismatch`.
:::

```pins

MojoGrimoire.Comptime.mayHaveMember 7142713814762295324

MojoGrimoire.Comptime.appliedMember? 365642925340173636

MojoGrimoire.Comptime.appliedLibrary 17108048829110066193
MojoGrimoire.Comptime.unboundFunctions 316285542802940732
MojoGrimoire.Comptime.needsArguments 15672153266582759571

MojoGrimoire.Comptime.uncomputedMember 461716502928855664

MojoGrimoire.Comptime.collectionMethod 14272972736237367038
```
