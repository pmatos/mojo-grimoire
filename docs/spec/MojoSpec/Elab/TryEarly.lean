import VersoManual
import MojoGrimoire.Elab.TryEarly
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.TryEarly`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Values a handler keeps: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.callRaises MojoGrimoire.Elab.methodRaises MojoGrimoire.Elab.dunderRaises MojoGrimoire.Elab.exprRaises MojoGrimoire.Elab.exprsRaise MojoGrimoire.Elab.placeRaises MojoGrimoire.Elab.stmtRaises MojoGrimoire.Elab.blockRaises
*Definition: what may raise.* A call may raise when it calls `raise`, a
function or initializer declared `raises`, or a name the program does not
declare. A method call may raise when a struct declares a method of that
name that raises, or none declares one. A call of a function value may
raise when its type says so. An operator, a subscript and
a condition may raise when some struct declares a special method, one
whose name starts with `__`, that raises. `__enter__` and `__exit__` do not
count, since only a `with` calls them. An assignment may raise when its
target or its value may. An expression, place, statement
or block may raise when one of its parts may.
:::

:::readable MojoGrimoire.Elab.blockLeaves MojoGrimoire.Elab.isDrop MojoGrimoire.Elab.tryEarly MojoGrimoire.Elab.tryEarly_congr
*Definition: values only a handler uses.* In `try: body except: handler`,
a value that only the handler uses dies, on the path that completes the
body, right after the last statement of the body that may raise and the
values that statement destroys. So in

```
var x = T(1)
try:
    check(b)
    print("t2")
except:
    use(x)
```

$`x` dies right after `check(b)` returns, before `print("t2")`. A body
that leaves by `return`, `break` or `continue` after that statement, or
that has an `else` clause, or that is in a `with` whose `__exit__` takes
errors, keeps such a value to the end of the `try`.
Only which values the handler keeps matters, not their order.
:::

:::readable MojoGrimoire.Elab.spareFor MojoGrimoire.Elab.spareFor_congr
*Definition: values a `finally` keeps.* In a `try` inside the protected
body of a `finally`, the handler does not start by destroying a value
that the `finally` still uses: that value dies after the `finally` runs.
Only which values the `finally` uses matters, not their order.
:::

```pins
MojoGrimoire.Elab.spareFor_congr 14313079684200060745

MojoGrimoire.Elab.spareFor 11328076387074589363

MojoGrimoire.Elab.callRaises 11107036495471961148

MojoGrimoire.Elab.methodRaises 2637108068919096678

MojoGrimoire.Elab.dunderRaises 18091893792209332850

MojoGrimoire.Elab.exprRaises 15623694576782147366

MojoGrimoire.Elab.exprsRaise 11844617455660431518

MojoGrimoire.Elab.placeRaises 3380251959757655727

MojoGrimoire.Elab.stmtRaises 1865133982978947032

MojoGrimoire.Elab.blockRaises 7318643243632541406

MojoGrimoire.Elab.blockLeaves 10910265768176013024

MojoGrimoire.Elab.isDrop 12001245674940805405

MojoGrimoire.Elab.tryEarly 13762592517378426006

MojoGrimoire.Elab.tryEarly_congr 14572507616626657816
```
