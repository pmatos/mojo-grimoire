import VersoManual
import MojoGrimoire.Comptime.Calls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls and other expressions of compile time: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.staticOpen MojoGrimoire.Comptime.isOpenMethod MojoGrimoire.Comptime.methodCall MojoGrimoire.Comptime.methodStep
*Rule: calling a method.* In a call of a static method on a struct
without brackets, `Box.make(4)`, the parameters of the struct come from the
arguments. A member of a type that is itself a type constructs a value when it
is called, as in `Self.T()`.
:::

:::readable MojoGrimoire.Comptime.sameType
*Rule: equal types.* `T == U` holds when both are one type. For a type parameter
this is known only when both sides are the same. Otherwise the answer is a
condition that a claim or a `comptime if` may decide.
:::

:::readable MojoGrimoire.Comptime.callStep MojoGrimoire.Comptime.ownCopy? MojoGrimoire.Comptime.exprStep
*Definition: reading an expression.* Each name of compile-time code in an
expression is replaced by what it stands for, and each call by one of the
declaration, or of the C function, that it runs. `external_call` with no
arguments after it is outside the subset. The rest of the expression stays as it is.
A function of the library that stands behind a name, such as the one that gives
`stderr`, is reached like any other.
`N^`, for a constant or a type `N`, is `transferFromConstant`.
In `V[Int, _](x)`, the call of a struct that takes an origin beside other parameters, only the
others choose the instance. The origins stay in the type of the value.
:::

```pins
MojoGrimoire.Comptime.staticOpen 16419889115017405828

MojoGrimoire.Comptime.isOpenMethod 5254724410592105657

MojoGrimoire.Comptime.methodCall 4351583944022058725

MojoGrimoire.Comptime.methodStep 8442296851327400843

MojoGrimoire.Comptime.sameType 11876443661277083607

MojoGrimoire.Comptime.callStep 17145392320050179470

MojoGrimoire.Comptime.exprStep 12452019315176996752

MojoGrimoire.Comptime.ownCopy? 17794849620575007774
```
