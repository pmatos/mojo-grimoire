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

:::readable MojoGrimoire.Parse.BodyScope.within MojoGrimoire.Parse.BodyScope.leaving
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

:::readable MojoGrimoire.Parse.errorExit? MojoGrimoire.Parse.takesError
*Definition: the `__exit__` for errors.* It is chosen before the type of the
error is known: it is the only `__exit__` that can be called with one
argument by position, whatever type its parameter has. One that takes the
error `mut` or by keyword only, or that needs another argument, is none. When
two of them fit, neither is called, and the plain one runs on an error too.
:::

:::readable MojoGrimoire.Parse.BodyScope.errorHandler
*Rule: stopping an error.* The result of the `__exit__` for errors is a
condition. When it holds, the error ends there and the statement after the
`with` runs next. Otherwise the error is raised again. So the end of the
`with` can be reached from each call in the body that may raise: a function
whose body returns inside such a `with` needs a `return` after it.
:::

:::readable MojoGrimoire.Parse.TyEnv.wrongExit?
*Rule: an `__exit__` that is never needed.* When no error can leave the body,
the `__exit__` for errors is still validated in a function that may raise and
in a `try`: its result must be a condition, `missingMethod` otherwise. In a
function that may raise, outside a `try`, its parameter must also have a type
that can be raised as an `Error`, `typeMismatch` otherwise. That is an
`Error`, or a type that can be written, such as `Int`.
:::

```pins
MojoGrimoire.Parse.TyEnv.managerMethods 13072201253899098732

MojoGrimoire.Parse.TyEnv.managerCall 928867003459154781

MojoGrimoire.Parse.TyEnv.holdsManager 4164512893079146366

MojoGrimoire.Parse.consumesSelf 4927281078086992226

MojoGrimoire.Parse.structOf 16451038595753032477

MojoGrimoire.Parse.TyEnv.notEntered? 7853761830651128823

MojoGrimoire.Parse.failing 7931174801143145292

MojoGrimoire.Parse.TyEnv.entering 7872228634529804188

MojoGrimoire.Parse.TyEnv.entersInRegisters 11674434319530476384

MojoGrimoire.Parse.BodyScope.implied 15561656871636768108

MojoGrimoire.Parse.BodyScope.within 2254177877308172748

MojoGrimoire.Parse.BodyScope.leaving 12931192618488279258

MojoGrimoire.Parse.errorExit? 9921182613016394078

MojoGrimoire.Parse.takesError 1281938489754410521

MojoGrimoire.Parse.BodyScope.errorHandler 10680594977541978694

MojoGrimoire.Parse.TyEnv.wrongExit? 7824934150480695350
```
