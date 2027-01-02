import VersoManual
import MojoGrimoire.Comptime.LambdaOrder
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a call tells before a function without a name: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.leavesOut MojoGrimoire.Comptime.withLeftOut
*Rule: the types that it leaves out.* A `lambda` that writes the types of all its parameters and of
its result stands by itself. Any other that is an argument takes what it leaves out from the function type that is expected.

- A parameter without a type has the type and the convention of the one at its place there.
- Without `->`, its value converts to the result there: where `def(Int) -> Float64` is
  expected, `lambda (a): 1` gives `1.0`. Where the result is `None` or a reference, the
  type is that of the value, which then does not fit.
- Without `raises`, it may raise what that type may.
:::

:::readable MojoGrimoire.Comptime.expectedTypes MojoGrimoire.Comptime.toldBefore MojoGrimoire.Comptime.untold MojoGrimoire.Comptime.lambdasInOrder
*Rule: what is told before an argument.* Where a call fits one declaration, and a
type that the `lambda` leaves out names a parameter in brackets, the call must have told that one before the
`lambda`:

- in its brackets, as `g[Int](lambda (a): a + 1)` does, or by the type of the receiver;
- by an argument for a parameter that stands before, or by the default value of one: with
  `def g[T: Movable, F: def(T)](x: T, f: F)`, the `a` of `g(1, lambda (a): print(a))` is an `Int`.
  A function that is such an argument tells what its bound names.

If nothing has told it, the call is an error, first that of an argument before the `lambda`: `g([], lambda (a): 1)`
is `typeMismatch` for `x: List[T]`, since `[]` tells no `T`. A type that the `lambda` writes itself needs
nothing. An error type that is not known yet is `Never`, so an expression that raises is `typeMismatch` there.
:::

:::readable MojoGrimoire.Comptime.MayRun MojoGrimoire.Comptime.MayRun.scope MojoGrimoire.Comptime.mayRun MojoGrimoire.Comptime.methodsMayRun
*Definition: the declarations that a call may run.* They are the functions of the name that is called, the
initializers of the type, or the methods of that name of the receiver's type. Where the
arguments fill the parameters of one of them only, that one says what is expected.
:::

```pins
MojoGrimoire.Comptime.leavesOut 941896825687023026

MojoGrimoire.Comptime.withLeftOut 7557398180392083842

MojoGrimoire.Comptime.expectedTypes 12891144760884403671

MojoGrimoire.Comptime.toldBefore 6069745275490495449

MojoGrimoire.Comptime.untold 6487461389238533756

MojoGrimoire.Comptime.lambdasInOrder 6241802308860693656

MojoGrimoire.Comptime.MayRun 16830843385986616085

MojoGrimoire.Comptime.MayRun.scope 16514761174238724375

MojoGrimoire.Comptime.mayRun 835509567571361464

MojoGrimoire.Comptime.methodsMayRun 7828706608922162069
```
