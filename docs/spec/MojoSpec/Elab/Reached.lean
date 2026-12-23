import VersoManual
import MojoGrimoire.Elab.Reached
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.Reached`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Branches that can run: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.stmtLeaks MojoGrimoire.Elab.blockLeaks
*Definition: errors that leave a statement.* An error may leave a
statement when the statement may raise, with three exceptions. A `try`
catches what its protected body raises, so only an error of its handler,
when an error of the body reaches it, or of its `else` clause leaves it. A
`finally` lets through what its body and its cleanup raise. In a `with` whose
`__exit__` takes errors, what the plain `__exit__` raises leaves it. A branch
that a literal condition rules out never
runs, so its errors never leave. So in

```
try:
    try:
        check(1)
    except:
        print("inner")
    print("after")
except:
    use(x)
```

no error reaches the outer handler, since the inner one catches all that
`check` raises.
:::

:::readable MojoGrimoire.Elab.stmtTakes MojoGrimoire.Elab.blockTakes MojoGrimoire.Elab.waysOf
*Definition: the ways out of a body.* A statement may leave by a `return`
that it holds, by an error that may leave it, and by a `break` or a
`continue` of a loop around it. A case of a `match` leaves by its failure too.
An error that goes `around` a handler has left
the `try` as an error, so it is not counted apart. The cleanup of a `finally` has a copy for
each way by which its body may leave, and so has the plain `__exit__` of a
`with` whose other `__exit__` takes the errors.
:::

:::readable MojoGrimoire.Elab.armsRun MojoGrimoire.Elab.runArms
*Definition: branches that can run.* The first branch of an `if` can run
unless its condition is a literal `False`, and the second unless it is a
literal `True`. The handler of a `try` follows the statements of the body that
raise, and not the start of the `try`, so what it needs is not live there on
its account, and the cases after a case follow its tests in the same way. A cleanup and an
`else` clause follow the end of the body. An `if` reads, for a branch that cannot run, what the other
branch reads, so such a branch keeps no value alive before the `if`.
:::

```pins
MojoGrimoire.Elab.runArms 639773899589377005

MojoGrimoire.Elab.armsRun 7901912664397334706

MojoGrimoire.Elab.blockLeaks 8652340876594653168

MojoGrimoire.Elab.stmtLeaks 11385079810899467209

MojoGrimoire.Elab.stmtTakes 18026788941050945520

MojoGrimoire.Elab.blockTakes 6859633812854520964

MojoGrimoire.Elab.waysOf 17134531733769140124
```
