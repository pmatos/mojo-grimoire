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
into it, and a variable is copied, or moved at its last use, as in any call. An `__exit__` that only an
extension declares is not called.
:::

:::readable MojoGrimoire.Parse.TyEnv.notEntered?
*Rule: a manager that cannot be entered.* The name of a type is no manager,
which is `typeAsValue`. A type with no `__enter__` gives `missingMethod`. When each `__enter__` of the type consumes the manager and
the type has an `__exit__` too, nothing would be left to call it on, which is
`consumingManager`. Both are found once the manager is typed, before the
errors of the target and of the body.
:::

:::readable MojoGrimoire.Parse.TyEnv.entering MojoGrimoire.Parse.TyEnv.entersInRegisters MojoGrimoire.Parse.inRegisters MojoGrimoire.Parse.BodyScope.implied
*Rule: entering.* The value that `__enter__` returns goes to the target. When
the target is a place such as `xs[f()]`, the type of the value decides what
comes first. A value that is passed in registers, such as an `Int` or an
`Optional[Int]`, is ready
before `f()` runs. Any other value is built in its place, so `f()` runs, and
the value that was there dies, before `__enter__` is called, as in an
assignment.
:::

:::readable MojoGrimoire.Parse.BodyScope.within MojoGrimoire.Parse.BodyScope.leaving MojoGrimoire.Parse.BodyScope.asOneError MojoGrimoire.Parse.TyEnv.enteringBody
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

A body that no `__exit__` for errors leaves gives its errors one type, that of the
error in a handler for all of them. So when the body calls a function that raises
`EA` and one that raises `EB`, an `Error` leaves the `with`, and `except EA`
around it does not take that.

A static `__exit__` is given the manager as an argument. One that has no other
parameter is called in a function that cannot raise, and is `arityMismatch` in
one that can.
:::

:::readable MojoGrimoire.Parse.errorExit? MojoGrimoire.Parse.takesError MojoGrimoire.Parse.paramsAfterSelf MojoGrimoire.Parse.openExit? MojoGrimoire.Parse.TyEnv.errorExitAt?
*Definition: the `__exit__` for errors.* It is chosen before the type of the
error is known: it is the only `__exit__` that can be called with one
argument by position, whatever type its parameter has. One that takes the
error `mut` or by keyword only, or that needs another argument, is none. The variables that
it takes for a function in the manager do not count. When
two of them fit, neither is called, and the plain one runs on an error too. One
with parameters in brackets fits when the type of its error is one of them, `Q`,
and asks for nothing but to be moved, copied or destroyed. A bound such as
`Writable`, which not every error has, does not fit, and nor does `List[Q]`. It is
called only when none without parameters in brackets fits. `Q` is then the type
that the error has in a handler for all errors of the body:

```
def __exit__(self): ...
def __exit__[Q: AnyType](self, e: Q) -> Bool: ...
```

A static one that takes an error fits, if there is none with a receiver, but no
call of it does, since it is given the manager too: it is
`noMatchingMethod` in a function that may raise and in a `try`.
:::

:::readable MojoGrimoire.Parse.BodyScope.errorHandler MojoGrimoire.Parse.BodyScope.raisedAgain MojoGrimoire.Parse.exitErrorTy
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
MojoGrimoire.Parse.TyEnv.managerMethods 9052333745144835744

MojoGrimoire.Parse.TyEnv.managerCall 15632521555069220698

MojoGrimoire.Parse.TyEnv.holdsManager 13377188831219497191

MojoGrimoire.Parse.consumesSelf 10076226661816817447

MojoGrimoire.Parse.structOf 3922571004299944146

MojoGrimoire.Parse.TyEnv.notEntered? 6955207649305585179

MojoGrimoire.Parse.TyEnv.entering 7127126210835714828

MojoGrimoire.Parse.TyEnv.entersInRegisters 12620092634404651065

MojoGrimoire.Parse.BodyScope.implied 12857048396532229025

MojoGrimoire.Parse.BodyScope.within 13057371821866484162

MojoGrimoire.Parse.BodyScope.leaving 4928222339868825547

MojoGrimoire.Parse.errorExit? 9333483015595327812

MojoGrimoire.Parse.takesError 12658150989977286228

MojoGrimoire.Parse.BodyScope.errorHandler 12127836536481268867

MojoGrimoire.Parse.TyEnv.wrongExit? 6817846801368830424

MojoGrimoire.Parse.TyEnv.enteringBody 15042516936857195038

MojoGrimoire.Parse.TyEnv.errorExitAt? 14542554548344852035

MojoGrimoire.Parse.exitErrorTy 15972726744668572487

MojoGrimoire.Parse.paramsAfterSelf 4608457686697154172

MojoGrimoire.Parse.openExit? 18159301546671060246

MojoGrimoire.Parse.inRegisters 13440706919130825446

MojoGrimoire.Parse.BodyScope.asOneError 7010292806546770405

MojoGrimoire.Parse.BodyScope.raisedAgain 8266177646215040355
```
