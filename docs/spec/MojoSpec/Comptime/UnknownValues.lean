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

```pins
MojoGrimoire.Comptime.unknownValue 241049720840183266

MojoGrimoire.Comptime.lackedType 9729508475088059922

```
