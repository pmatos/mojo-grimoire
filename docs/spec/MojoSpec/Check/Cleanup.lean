import VersoManual
import MojoGrimoire.Check.Cleanup
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Cleanup`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Cleanups: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.checkFinally MojoGrimoire.Check.checkWay MojoGrimoire.Check.leaveBy
*Rule: a cleanup on every way.* The cleanup of a `finally` is validated for
each way that leaves its body, and for the normal end when it is reached. On
each way it starts from the state that the way leaves, two statements that
leave by the same way being joined as two branches are. Then the way goes
on, from the state that the cleanup leaves: to the next cleanup around it,
to the loop, to the handler of its error, or out of the function. So a
variable that the body moves before it returns is missing in the cleanup on
that way alone:

```
def f(k: Int) -> Int:
    var a = W(1)
    try:
        if k == 1:
            eat(a^)
            return 5
        eat(a^)
        a = W(2)
    finally:
        use(a)
    return 6
```

gives `uninitializedUse` for the use of `a` after `return 5`. A type error in
the cleanup is reported once, since types do not depend on the way.
:::

:::readable MojoGrimoire.Check.checkLeaving MojoGrimoire.Check.passErrors
*Rule: a cleanup on every way but an error's.* When a `with` has an
`__exit__` for errors, its plain `__exit__` runs at the normal end of the
body, and before a `return`, a `break` or a `continue` leaves it, each a way
of its own as above. An error of the body goes to the other `__exit__`. One
that the plain `__exit__` raises goes past both, to the clause around the
`with`.
:::

:::readable MojoGrimoire.Check.resultState
*The result that waits.* The value of a `return` is made before the
cleanup, and it waits in a variable of its own, which no program can name,
until the function returns or the cleanup leaves another way.
:::

:::readable MojoGrimoire.Check.leavesFunction MojoGrimoire.Check.endDying
*Parameters that die field by field.* On a way that leaves the function,
each field of a `deinit` parameter that the cleanup does not use has died
before the cleanup starts.
:::

```pins
MojoGrimoire.Check.checkFinally 13916227726110944004

MojoGrimoire.Check.checkWay 14397534348150858913

MojoGrimoire.Check.leaveBy 1396002286741754338

MojoGrimoire.Check.resultState 1938948694233647299

MojoGrimoire.Check.leavesFunction 14549273852203108108

MojoGrimoire.Check.endDying 10724136021593192439

MojoGrimoire.Check.checkLeaving 8914405040344218031

MojoGrimoire.Check.passErrors 17560418863832764363
```
