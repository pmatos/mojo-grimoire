import VersoManual
import MojoGrimoire.Comptime.LambdaTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Functions without a name as arguments: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.boundType MojoGrimoire.Comptime.expectedTypes MojoGrimoire.Comptime.toldBefore MojoGrimoire.Comptime.untold MojoGrimoire.Comptime.withLambdas
*Rule: what is expected of an argument.* A `lambda` that is an argument takes the types that it leaves
out from the type of the parameter that it fills, or from the function type that bounds this. Where a
type that it leaves out names a parameter in brackets, the call must have told that one before the
`lambda`:

- in its brackets, as `g[Int](lambda (a): a + 1)` does, or by the type of the receiver;
- by an argument for a parameter that stands before, or by the default value of one: with
  `def g[T: Movable, F: def(T)](x: T, f: F)`, the `a` of `g(1, lambda (a): print(a))` is an `Int`.
  A function that is such an argument tells what its bound names.

If nothing has told it, the call is an error, first that of an argument before the `lambda`: `g([], lambda (a): 1)`
is `typeMismatch` for `x: List[T]`, since `[]` tells no `T`. A type that the `lambda` writes itself needs
nothing. An error type that is not known yet is `Never`, so an expression that raises is `typeMismatch` there.
:::

:::readable MojoGrimoire.Comptime.MayRun MojoGrimoire.Comptime.MayRun.scope MojoGrimoire.Comptime.calleesOf MojoGrimoire.Comptime.methodsOf
*Definition: the declarations that a call may run.* They are the functions of the name that is called, the
initializers of the type, or the methods of that name of the receiver's type. The first whose
parameters the arguments fill is the one that says what is expected.
:::

```pins
MojoGrimoire.Comptime.untold 6487461389238533756

MojoGrimoire.Comptime.methodsOf 12626105429794845185

MojoGrimoire.Comptime.calleesOf 5149800347245466732

MojoGrimoire.Comptime.MayRun.scope 16514761174238724375

MojoGrimoire.Comptime.MayRun 16830843385986616085

MojoGrimoire.Comptime.withLambdas 6210898093131423179

MojoGrimoire.Comptime.toldBefore 6069745275490495449

MojoGrimoire.Comptime.expectedTypes 12891144760884403671

MojoGrimoire.Comptime.boundType 18168770067861048962
```
