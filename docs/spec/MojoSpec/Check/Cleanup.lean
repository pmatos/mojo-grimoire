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

:::readable MojoGrimoire.Check.checkFinally MojoGrimoire.Check.goWay MojoGrimoire.Check.checkWay MojoGrimoire.Check.leaveBy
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
the cleanup is reported once, since types do not depend on the way. Errors of
different types are different ways. Whether a function needs a `return` after
such a statement is decided before, as if every way went on past the cleanup:
even a `return` in the cleanup does not count there.
:::

:::readable MojoGrimoire.Check.checkLeaving MojoGrimoire.Check.passErrors
*Rule: a cleanup on every way but an error's.* When a `with` has an
`__exit__` for errors, its plain `__exit__` runs at the normal end of the
body, and before a `return`, a `break` or a `continue` leaves it, each a way
of its own as above. An error of the body goes to the other `__exit__`. One
that the plain `__exit__` raises goes past both, to the clause around the
`with`.
:::

:::readable MojoGrimoire.Check.checkEnds
*Rule: the ends of a protected body.* In a function that raises, or in a
`try`, the body of a `with` whose manager has an `__exit__` for errors also
counts as one that raises an error at each of its other ends: the normal one, a
`return`, a `break` and a `continue`. The `__exit__` does not stop that error,
which goes on to the clause around the `with`. So here the `except` can be
reached, although the body raises nothing, and the function needs a `return`
after it:

```
def f() -> Int:
    try:
        with Guard() as g:
            return 1
    except:
        pass
```

The `except` starts from the values that the body leaves at those ends. A body
that has none, since it ends in a loop without an end, leaves the `except` as a
handler that no error reaches while others are raised.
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
MojoGrimoire.Check.checkFinally 13479909464302062089

MojoGrimoire.Check.checkWay 8996108475272952984

MojoGrimoire.Check.leaveBy 11370298493935494261

MojoGrimoire.Check.resultState 4833808451592354657

MojoGrimoire.Check.leavesFunction 7724392323364443388

MojoGrimoire.Check.endDying 15272814874607277318

MojoGrimoire.Check.checkLeaving 16743548810597680491

MojoGrimoire.Check.passErrors 6182186945048958786

MojoGrimoire.Check.goWay 5335417964561525484

MojoGrimoire.Check.checkEnds 8899282703090736825
```
