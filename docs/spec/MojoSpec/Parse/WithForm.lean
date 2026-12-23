import VersoManual
import MojoGrimoire.Parse.WithForm
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The syntax of a with statement" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.withForm MojoGrimoire.Parse.withHead MojoGrimoire.Parse.withinHead MojoGrimoire.Parse.bodyHead MojoGrimoire.Parse.enterCall
*Definition: the parts of a `with`.* `with M as x: body` has three scopes,
one in the other. The outer one holds the manager `M`. The next one starts
once the manager is there: it calls `M.__enter__()` and gives `x` its value.
The body has a scope of its own, so that it may declare another `x`.
`with A as x, B as y: body` is `with A as x:` around `with B as y: body`.
:::

:::readable MojoGrimoire.Parse.heldManager MojoGrimoire.Parse.standsAt? MojoGrimoire.Parse.managerName
*Definition: where the manager is.* A variable, or a field of one, is used
where it is, and the body may change it. Any other manager is evaluated once
and kept: a new value in a hidden variable that owns it, and an element, or
what a returned reference names, through a hidden reference.
:::

:::readable MojoGrimoire.Parse.WithTarget MojoGrimoire.Parse.bindEntered MojoGrimoire.Parse.storedValue MojoGrimoire.Parse.standingPart MojoGrimoire.Parse.calledPart MojoGrimoire.Parse.enteredName MojoGrimoire.Parse.storedName
*Definition: the target.* `as x` and `as var x` declare a variable of the
block, `as ref x` binds a reference, and `as (a, b)` takes a tuple apart. With
no target, or with `as _`, a hidden variable holds the value. `as h.v`,
`as xs[i]` and `as f(h)`, where `f` returns a reference, assign the value to
that place. The value is then in the variable, or the part of one, that the
place lies in.
:::

:::readable MojoGrimoire.Parse.leavingErrorName MojoGrimoire.Parse.failedName
*Hidden names.* The error that ends a body has a name that no program can
write, and so has the declaration that stands for a method that does not fit.
:::

```pins
MojoGrimoire.Parse.withForm 5911805780299144730

MojoGrimoire.Parse.withHead 7264149199513296053

MojoGrimoire.Parse.withinHead 10685278903341158923

MojoGrimoire.Parse.bodyHead 12274205483756472296

MojoGrimoire.Parse.enterCall 10264739176771579033

MojoGrimoire.Parse.heldManager 406612295952356017

MojoGrimoire.Parse.standsAt? 14116294520839485665

MojoGrimoire.Parse.managerName 18221263821865667907

MojoGrimoire.Parse.WithTarget 5217163441739378827

MojoGrimoire.Parse.bindEntered 17524543896295575711

MojoGrimoire.Parse.storedValue 8693115718035344420

MojoGrimoire.Parse.standingPart 8785222618573173542

MojoGrimoire.Parse.calledPart 17774137964220316547

MojoGrimoire.Parse.enteredName 5617963972068376062

MojoGrimoire.Parse.storedName 1335966490476229259

MojoGrimoire.Parse.leavingErrorName 7712640720238034989

MojoGrimoire.Parse.failedName 8057710168241371680
```
