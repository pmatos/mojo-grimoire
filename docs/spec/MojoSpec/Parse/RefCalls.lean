import VersoManual
import MojoGrimoire.Parse.RefCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.RefCalls` (ADR-2026-11-15-2030). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Fields of calls: readable blocks" =>

:::moduleDocs
:::

A call that returns a reference names a location, and a field, an element
or a method may be read from it, as in `f(p).a`, `f(p)[0]` and `f(p).m()`.
It means what binding the call with `ref` right before the statement and
reading from the bound name means:

```
ref x = f(p)
print(x.a)
```

So the location is read as late as any place is, an assignment through the
call runs the call before the index and the value, and the location may be
changed only when the reference may be.

The binding runs the call first in its statement. The specification
therefore reads such a form only when nothing with an effect comes before
the call: no call, operator, transfer or subscript in the same statement. It
leaves out the right operand of `and` and `or` and the condition of a
`while`, which run the call a different number of times.

:::readable MojoGrimoire.Parse.refCallPrefix MojoGrimoire.Parse.isRefCallName MojoGrimoire.Parse.freshRefName
*Definition: the bound name.* The name that binds a call is
`__call_ref` followed by a number. It is no identifier of the program. Only the names
created for these bindings count, even if a source name has the same prefix.
:::

:::readable MojoGrimoire.Parse.sawEffect MojoGrimoire.Parse.sawSubscript MojoGrimoire.Parse.forgetSubscripts MojoGrimoire.Parse.startOperands MojoGrimoire.Parse.cleanSoFar
*Definition: what has been read.* A statement, and each condition of an
`if`, starts with nothing read. A call, an operator, a transfer or a
subscript is remembered. A field of a source variable also prevents
moving a later call ahead of a possible field error. At `=`, an integer
literal index can be forgotten. A computed index still prevents moving a
call, since a list takes the index before the value and a setter may take
it later.
:::

:::readable MojoGrimoire.Parse.bindCall MojoGrimoire.Parse.takeCalls
*Rule: binding a call.* A call whose field, element or method is read is
bound to a new name, and the place is that name. It is outside the subset
unless nothing with an effect was read before the call. The effects of the
call's own arguments belong to it, so a further call may be bound after it.
The bindings stand before the statement in the order in which the calls
run.
:::

:::readable MojoGrimoire.Parse.rejectLoopCalls
*Rule: the condition of a loop.* No call may be bound in the condition of a
`while`.
:::

```pins
MojoGrimoire.Parse.refCallPrefix 7629902910221285527

MojoGrimoire.Parse.isRefCallName 894550215928006629

MojoGrimoire.Parse.freshRefName 15402598458653843963

MojoGrimoire.Parse.sawEffect 1366850813005953496

MojoGrimoire.Parse.sawSubscript 12603592279398299735

MojoGrimoire.Parse.forgetSubscripts 1001154705085123564

MojoGrimoire.Parse.startOperands 4851106040156904815

MojoGrimoire.Parse.cleanSoFar 14675297330984340986

MojoGrimoire.Parse.bindCall 16870418268035950472

MojoGrimoire.Parse.takeCalls 16611951715890892919

MojoGrimoire.Parse.rejectLoopCalls 16883346635428489335
```
