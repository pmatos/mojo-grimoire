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

:::readable MojoGrimoire.Parse.leavingErrorName MojoGrimoire.Parse.failedName MojoGrimoire.Parse.onErrorCall MojoGrimoire.Parse.toldExit? MojoGrimoire.Parse.onExitCall MojoGrimoire.Parse.toldArgs
*Hidden names.* The error that ends a body has a name that no program can
write, and so has the declaration that stands for a method that does not fit. When
the `__exit__` for errors is generic, the head of the scope of the manager
holds the call of it with its parameters known. It also holds the variables that
functions in the manager refer to.
:::

```pins

MojoGrimoire.Parse.withForm 11645640397969076781

MojoGrimoire.Parse.withHead 5567558502948944969

MojoGrimoire.Parse.withinHead 15929952641664299357

MojoGrimoire.Parse.bodyHead 11547775459788197507

MojoGrimoire.Parse.enterCall 6087155929300641204

MojoGrimoire.Parse.heldManager 2675795155337014655

MojoGrimoire.Parse.standsAt? 11149755059501528266

MojoGrimoire.Parse.managerName 11151452340102767027

MojoGrimoire.Parse.WithTarget 6085282516317544249

MojoGrimoire.Parse.bindEntered 12794514369667051466

MojoGrimoire.Parse.storedValue 1186093855514406811

MojoGrimoire.Parse.standingPart 6205697044583301794

MojoGrimoire.Parse.calledPart 6748692739224056002

MojoGrimoire.Parse.enteredName 10012387181811173124

MojoGrimoire.Parse.storedName 3663889103493794054

MojoGrimoire.Parse.leavingErrorName 12446645115607099199

MojoGrimoire.Parse.failedName 2636533099111588895

MojoGrimoire.Parse.onExitCall 5697021877358536918

MojoGrimoire.Parse.toldArgs 7472888359610130573

MojoGrimoire.Parse.onErrorCall 13290596766955595303

MojoGrimoire.Parse.toldExit? 3699195911557251424
```
