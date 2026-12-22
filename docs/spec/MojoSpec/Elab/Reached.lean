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

:::readable MojoGrimoire.Elab.stmtLeaks MojoGrimoire.Elab.blockLeaks MojoGrimoire.Elab.handlerReached
*Definition: errors that leave a statement.* An error may leave a
statement when the statement may raise, with three exceptions. A `try`
catches what its protected body raises, so only an error of its handler
or of its `else` clause leaves it. A `finally` lets through what its body
and its cleanup raise. A branch that a literal condition rules out never
runs, so its errors never leave. An error of the protected body of a
`try` reaches the handler when it may leave that body, the part before
`else` when there is one. So in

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
`continue` of a loop around it. The cleanup of a `finally` has a copy for
each way by which its body may leave.
:::

:::readable MojoGrimoire.Elab.armsRun MojoGrimoire.Elab.runArms
*Definition: branches that can run.* The first branch of an `if` can run
unless its condition is a literal `False`, and the second unless it is a
literal `True`. The handler of a `try` runs only when an error of its body
reaches it. An `if` reads, for a branch that cannot run, what the other
branch reads, so such a branch keeps no value alive before the `if`.
:::

```pins
MojoGrimoire.Elab.runArms 2541924478205199979

MojoGrimoire.Elab.armsRun 2778966979294768176

MojoGrimoire.Elab.handlerReached 9443195783734584876

MojoGrimoire.Elab.blockLeaks 5615986346546589344

MojoGrimoire.Elab.stmtLeaks 1224979586207394980

MojoGrimoire.Elab.stmtTakes 13404403203390512307

MojoGrimoire.Elab.blockTakes 4097306709011136925

MojoGrimoire.Elab.waysOf 250383078113206146
```
