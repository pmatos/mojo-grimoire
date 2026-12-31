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

:::readable MojoGrimoire.Comptime.chosenCall MojoGrimoire.Comptime.chosenCalls MojoGrimoire.Comptime.literalPart MojoGrimoire.Comptime.holdsWhole MojoGrimoire.Comptime.wholeFloat MojoGrimoire.Comptime.writtenDefault?
*Rule: the arguments of a value in brackets.* A value that an initializer makes stands in its normal form
as a call of the initializer that is chosen, with all its arguments: each one converted to the type of its
parameter, and each default where none is given. So when `C(a, b=0)` is that initializer, `P[C(1)]`,
`P[C(1, 0)]` and `P[C(1, b=0)]` are one type. An integer literal that becomes a float is another value
than a float literal, so `P[C(2)]` and `P[C(2.0)]` are two types where `a` is a `Float64`. The same holds
of the elements of a list literal.
:::

```pins
MojoGrimoire.Comptime.chosenCall 0

MojoGrimoire.Comptime.chosenCalls 0

MojoGrimoire.Comptime.literalPart 0

MojoGrimoire.Comptime.holdsWhole 0

MojoGrimoire.Comptime.wholeFloat 0

MojoGrimoire.Comptime.writtenDefault? 0

MojoGrimoire.Comptime.unknownValue 14622664396446892064
```
