import VersoManual
import MojoGrimoire.Elab.RaiseEdges
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.RaiseEdges`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The two ways out of a statement that may raise: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.edge MojoGrimoire.Elab.edgesOf MojoGrimoire.Elab.edgeStmt MojoGrimoire.Elab.edgeBlock
*Definition: the way of the error.* A statement that may raise goes on to
the next statement, or along its error to the handler, to the cleanup or out
of the function. To find where values end, each such statement is followed by
a branch that stands for its error, and the values that only the error
needs die at the start of the other side. An assignment and a `return` have
such a branch before them too, since an error reaches neither the store nor
the end of the function: what the store would replace stays for the error. In

```
var u = T(1)
var v = T(2)
try:
    u = give()
    print("got", u.n)
except:
    print("handler", u.n, v.n)
```

both $`u` and $`v` hold their first value until `give` is done. If it raises,
the handler reads both. If it returns, they die before `got` is printed.
A `raise` already is such a way. The condition of an `if` or of a loop
has its branch at the start of each block that follows it. What a `with` whose
`__exit__` takes errors does at a normal end of its body has one before its first
statement: a value that the handler outside the `with` reads lives until right
before `__exit__`, even if nothing in the body raises.
:::

:::readable MojoGrimoire.Elab.clearEdge MojoGrimoire.Elab.clearEdges
*Definition: after the statement.* What ends at the start of the other side
of such a branch ends right after the statement, if a value is still there. The
branches themselves are no part of the explicit form. What would end before the
statement is what a store replaces, which the store ends, or a variable that
the `return` ends.
:::

:::readable MojoGrimoire.Elab.storedLast MojoGrimoire.Elab.settleStmt MojoGrimoire.Elab.settleBlock
*Definition: the stored value ends last.* When nothing reads the value that a
statement stores, it dies at once, but after the values that only the way of
the error still needed: those end as the call returns, before the store. If a
variable that holds the new value ends there, that variable is the last one.
:::

:::readable MojoGrimoire.Elab.edgedStmt MojoGrimoire.Elab.edgedBlock MojoGrimoire.Elab.withEdges
*Definition: ends found with the ways of errors.* The ends of the values of a
body are found with these branches in place, and then the branches are taken
out. A body that already has such a branch, which no program as written
has, is left without more of them.
:::

```pins
MojoGrimoire.Elab.edge 682608328515684236

MojoGrimoire.Elab.edgesOf 16106549652710562989

MojoGrimoire.Elab.edgeStmt 12880847896893047284

MojoGrimoire.Elab.edgeBlock 4793911532673405602

MojoGrimoire.Elab.clearEdge 4401274745633330233

MojoGrimoire.Elab.clearEdges 8052090757331155420

MojoGrimoire.Elab.storedLast 12087165758831542553

MojoGrimoire.Elab.settleStmt 14129602530003746471

MojoGrimoire.Elab.settleBlock 1403961480737177932

MojoGrimoire.Elab.edgedStmt 14559680556947754861

MojoGrimoire.Elab.edgedBlock 14618364976330115114

MojoGrimoire.Elab.withEdges 4882213694722157700
```
