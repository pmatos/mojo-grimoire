import VersoManual
import MojoGrimoire.Comptime.AppliedLibrary
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Library types with their arguments" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.mayHaveMember MojoGrimoire.Comptime.needsArguments MojoGrimoire.Comptime.appliedMember? MojoGrimoire.Comptime.appliedLibrary
*Rule: a library type with its arguments.* The size in `Array[Int, n]`,
`StaticTuple[Int, n]`, `IndexList[n]` and `BitSet[n]` is a constant of the type `Int`. A
member after the arguments is read from the type that they give: `List[Int].T` is
`Int`, and `List[Optional[Int]].T.T` is `Int` too. Without arguments a parameter has no
value, so `List.T` is `arityMismatch`. A name that the type does not have is `unknownAttribute`, and
a method or another member that has no value here is outside the subset.
:::

```pins

MojoGrimoire.Comptime.mayHaveMember 15065792796198509078

MojoGrimoire.Comptime.appliedMember? 365642925340173636

MojoGrimoire.Comptime.appliedLibrary 14099157829905126255

MojoGrimoire.Comptime.needsArguments 15672153266582759571
```
