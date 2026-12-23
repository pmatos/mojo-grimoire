import VersoManual
import MojoGrimoire.Parse.With
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a with statement does" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.managerMethods MojoGrimoire.Parse.TyEnv.managerCall MojoGrimoire.Parse.TyEnv.holdsManager MojoGrimoire.Parse.consumesSelf MojoGrimoire.Parse.structOf
*Definition: the methods of a manager.* The methods `__enter__` and
`__exit__` are those of the manager's type, called as any method is. One that
takes `var self` or `deinit self` consumes the manager. A new value is moved
into it, and a variable is copied, or moved at its last use, as in any call.
:::

:::readable MojoGrimoire.Parse.TyEnv.notEntered? MojoGrimoire.Parse.failing
*Rule: a manager that cannot be entered.* A type with no `__enter__` gives
`missingMethod`. When each `__enter__` of the type consumes the manager and
the type has an `__exit__` too, nothing would be left to call it on, which is
`consumingManager`. Both are found once the manager is typed, before the
errors of the target and of the body.
:::

:::readable MojoGrimoire.Parse.TyEnv.entering MojoGrimoire.Parse.TyEnv.entersInRegisters MojoGrimoire.Parse.BodyScope.implied
*Rule: entering.* The value that `__enter__` returns goes to the target. When
the target is a place such as `xs[f()]`, the type of the value decides what
comes first. A value that is passed in registers, such as an `Int`, is ready
before `f()` runs. Any other value is built in its place, so `f()` runs, and
the value that was there dies, before `__enter__` is called, as in an
assignment.
:::

:::readable MojoGrimoire.Parse.BodyScope.within MojoGrimoire.Parse.BodyScope.leaving MojoGrimoire.Parse.TyEnv.enteringBody
*Rule: leaving.* What happens on the way out depends on the type of the
manager.

- With an `__exit__`, the body is that of a `finally` that calls
  `M.__exit__()` and drops its result. The manager lives until then, and the
  value of `__enter__` dies at its last use.
- Without one, the manager dies right after `__enter__`, unless the value
  refers into it, and the value is kept until the body is left, on every way
  out. In

  ```
  with Held(1) as x:
      print(x.n)
      print("still")
  ```

  where `Held` has no `__exit__`, `x` dies after `still` is printed.
- With an `__exit__` for errors, an error of the body goes to that one, and
  every other way out to the plain one.
:::

:::readable MojoGrimoire.Parse.errorExit? MojoGrimoire.Parse.takesError MojoGrimoire.Parse.neverExit MojoGrimoire.Parse.TyEnv.errorExitAt?
*Definition: the `__exit__` for errors.* It is chosen before the type of the
error is known: it is the only `__exit__` that can be called with one
argument by position, whatever type its parameter has. One that takes the
error `mut` or by keyword only, or that needs another argument, is none. When
two of them fit, neither is called, and the plain one runs on an error too. One
with parameters in brackets is not called when a bound is a trait such as
`Writable`, which not every error has, or beside one that fits without them.
:::

:::readable MojoGrimoire.Parse.BodyScope.errorHandler MojoGrimoire.Parse.exitErrorTy
*Rule: stopping an error.* The result of the `__exit__` for errors is a
condition. When it holds, the error ends there and the statement after the
`with` runs next. Otherwise the error is raised again. Each error of
the body is made in the type of the parameter, or converted to it, before the
call, and is raised again in this type: one that does not convert is
`typeMismatch`, as in a function that raises this type. So the end of the
`with` can be reached from each call in the body that may raise: a function
whose body returns inside such a `with` needs a `return` after it.
:::

:::readable MojoGrimoire.Parse.TyEnv.wrongExit?
*Rule: an `__exit__` that is never needed.* When no error can leave the body,
the `__exit__` for errors is still validated in a function that may raise and
in a `try`: its result must be a condition, `missingMethod` otherwise. In a
function that may raise, outside a `try`, its parameter must also have a type
that the function can raise, `typeMismatch` otherwise. With `raises` alone that is
`Error`, or a type that can be written, such as `Int`.
:::

```pins
MojoGrimoire.Parse.TyEnv.managerMethods 17421588139675981611

MojoGrimoire.Parse.TyEnv.managerCall 15632521555069220698

MojoGrimoire.Parse.TyEnv.holdsManager 13377188831219497191

MojoGrimoire.Parse.consumesSelf 10076226661816817447

MojoGrimoire.Parse.structOf 13980478851819239508

MojoGrimoire.Parse.TyEnv.notEntered? 4617286237512257272

MojoGrimoire.Parse.failing 15595395581184601151

MojoGrimoire.Parse.TyEnv.entering 1820076797104982076

MojoGrimoire.Parse.TyEnv.entersInRegisters 17166591056399310258

MojoGrimoire.Parse.BodyScope.implied 12857048396532229025

MojoGrimoire.Parse.BodyScope.within 12130073710608321175

MojoGrimoire.Parse.BodyScope.leaving 3348164521070211225

MojoGrimoire.Parse.errorExit? 2159163217630871613

MojoGrimoire.Parse.takesError 14819984862275865995

MojoGrimoire.Parse.BodyScope.errorHandler 12114143488607796142

MojoGrimoire.Parse.TyEnv.wrongExit? 6418471444889488391

MojoGrimoire.Parse.TyEnv.enteringBody 7854777682139254076

MojoGrimoire.Parse.TyEnv.errorExitAt? 15293538017442139118

MojoGrimoire.Parse.exitErrorTy 18072822236811147166

MojoGrimoire.Parse.neverExit 17656419039097270386
```
