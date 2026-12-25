import VersoManual
import MojoGrimoire.Elab.Valued
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The variables that hold a value" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.Unvalued MojoGrimoire.Elab.Unvalued.join MojoGrimoire.Elab.unvaluedAfter MojoGrimoire.Elab.unvaluedBlock
*Rule: variables that may hold no value.* A declaration without a value and a move out of the whole variable
leave it without one, and an assignment gives it one. Where two paths meet, a variable has a value only if both
gave it one. A path that returns, raises or leaves the loop does not count at the end of the block.
In

```
var a = T(1)
var b = T(2)
var p: Pointer[T, MutUnsafeAnyOrigin] = Pointer(to=a)
if a.n == 1:
    take(b^)
print("x")
print(p[].n)
```

`p[]` does not use `b`. Here `take` has a `var` parameter. On the path that does not move `b`, it is destroyed after the branch, as if there were no pointer.
:::

:::readable MojoGrimoire.Elab.ownsReceiver MojoGrimoire.Elab.movedVars MojoGrimoire.Elab.movedVarsAt MojoGrimoire.Elab.movedVarsIn
*Definition: the variables that an expression moves.* `x^` moves `x`, unless it is only borrowed: in `_ = x^`,
in `x^.n`, and as the receiver of a method that does not take it as its own.
:::

```pins

MojoGrimoire.Elab.Unvalued 6822645373640970279

MojoGrimoire.Elab.Unvalued.join 5138672821584135754

MojoGrimoire.Elab.unvaluedAfter 3617838953884724929

MojoGrimoire.Elab.unvaluedBlock 10149292644408833178

MojoGrimoire.Elab.ownsReceiver 17810076587991011814

MojoGrimoire.Elab.movedVars 5136010131105660044

MojoGrimoire.Elab.movedVarsAt 16565600569953212851

MojoGrimoire.Elab.movedVarsIn 5518045473625434247
```
