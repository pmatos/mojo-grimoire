import VersoManual
import MojoGrimoire.Elab.RaisedEnds
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.RaisedEnds`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "What dies as the last call that may raise returns: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.Standing MojoGrimoire.Elab.apartFrom MojoGrimoire.Elab.reachUses
*Definition: where a statement stands.* The variables in scope with their
types, and the order in which they were declared. A value that the rest of the
statement still uses, to reach a place or to read it, is set apart from those
that may end early.
:::

:::readable MojoGrimoire.Elab.sparesField MojoGrimoire.Elab.apartFromAll
*Definition: what operands leave alone.* A value may end before the operands
that are evaluated later if they use nothing of it. For a field that holds even
when they use another field of the same variable: in $`s.a = f(give(n), s.b)`
the old value of $`s.a` ends as $`give` returns. Only operands that name what
they read can tell that.
:::

:::readable MojoGrimoire.Elab.endAt
*Definition: ending after an operation.* The values die once the operation has
its result, and those of them that hold nothing by then are passed over. If it
raises, they all stay. A value that the result refers into, or that a pointer in it leads to, stays as well, and
so does every one of them when the operation gives a reference by a getter.
:::

:::readable MojoGrimoire.Elab.valueRaises MojoGrimoire.Elab.skipsRaise MojoGrimoire.Elab.raisesAtOp MojoGrimoire.Elab.raisesLast
*Definition: which operation may raise.* A call may raise if its function says
so, and an operator if the method behind it does. The right operand of $`and`
and $`or` is not always evaluated. When the operation that may raise is the
whole value of a statement and gives a value of its own, no part of the
statement but its store comes after it.
:::

:::readable MojoGrimoire.Elab.turned? MojoGrimoire.Elab.endOnceRead
*Definition: ending once the operands are read.* Some calls read their operands
in another order than that of the parameters: a constant with a name comes after
the others. When such a call cannot raise itself but one of its operands may,
the values end once all of the operands are there, and before the call runs.
Those that the call reads where they are end as it returns.
:::

:::readable MojoGrimoire.Elab.endIn MojoGrimoire.Elab.endInArgs MojoGrimoire.Elab.endInPlace
*Definition: ending inside an expression.* The last operation of the
expression that may raise is found from the outside in: the operation itself,
else its last operand that may raise. The values that only the way of the
error needs die right there, before the operands that come later. In

```
try:
    print("got", give(n).n, last(3))
except:
    print("handler", v.n)
```

where only $`give` may raise, $`v` dies as $`give` returns, before $`last` is
called and before anything is printed. A value that another operand uses is not
among them. In $`a and give(n)` the values die in $`give` if it is called, and
after the whole operation if it is not.
:::

:::readable MojoGrimoire.Elab.ownTarget MojoGrimoire.Elab.amongEnds MojoGrimoire.Elab.keepingOld MojoGrimoire.Elab.endBeforeStore MojoGrimoire.Elab.sparingOld MojoGrimoire.Elab.endsOldAtTop
*Definition: the old value of an assignment.* The value that an assignment
replaces is needed until nothing can raise any more, so it is one of these
values. They die in the reverse order of their declaration. The old value of a
variable, or of a field of one, dies in its variable's place among them. That
of an element, or of what a reference refers to, dies after all of them, at the
store. What the call itself used last dies before any of them. After

```
var v = T(1)
var t = T(5)
var w = T(4)
try:
    t = give(n)
except:
    print("handler", v.n, t.n, w.n)
```

the values die in the order $`w`, the old value of $`t`, $`v`, and then the
result is stored. When the old value ends with the others once the call has
returned (`endsOldAtTop`), the assignment does not destroy it again
(`sparingOld`).
:::

:::readable MojoGrimoire.Elab.endStmt
*Definition: ending inside a statement.* The rule for each kind of statement.
A declaration whose whole value is the call that may raise needs nothing
more: what dies after it dies as the call returns. An assignment whose value
cannot raise may still raise as its target is found.
:::

:::readable MojoGrimoire.Elab.wayAfter MojoGrimoire.Elab.onlyRaised MojoGrimoire.Elab.endsArgsAfter MojoGrimoire.Elab.replacesNeeded
*Definition: what only the error needs.* The branch after a statement, which
stands for its error, tells which values only the way of the error needs: those
that end at the start of its other side. When the call at the top of the
statement used other values last, those die first, and the values that only the
error needed follow them after the statement. An assignment replaces a value
that is still needed if it is to a part, or to a variable that does not end
there.
:::

:::readable MojoGrimoire.Elab.endBlock MojoGrimoire.Elab.withEdges
*Definition: ends found with the ways of errors.* The ends of the values of a
body are found with the branches for errors in place. Then the values that only
an error needs are moved to the last operation that may raise, statement by
statement, and the branches are taken out. The condition of an $`if` ends early
what only the error needs on both of its ways. A body that already has such a
branch, which no program as written has, is left without more of them.
:::

```pins
MojoGrimoire.Elab.Standing 7603217595984335882

MojoGrimoire.Elab.apartFrom 12223154722469182180

MojoGrimoire.Elab.reachUses 10242481363483957888

MojoGrimoire.Elab.endAt 11798058319451985415

MojoGrimoire.Elab.valueRaises 4736662029137510196

MojoGrimoire.Elab.skipsRaise 13792802109255780953

MojoGrimoire.Elab.raisesAtOp 10955443495504133054

MojoGrimoire.Elab.raisesLast 16948797541085423933

MojoGrimoire.Elab.endIn 3897436431972025649

MojoGrimoire.Elab.endInArgs 4823408342464089000

MojoGrimoire.Elab.endInPlace 7172604019066694115

MojoGrimoire.Elab.ownTarget 12085248384735367289

MojoGrimoire.Elab.amongEnds 483926797968569913

MojoGrimoire.Elab.keepingOld 16543619515669672935

MojoGrimoire.Elab.endBeforeStore 9737433848114986179

MojoGrimoire.Elab.endStmt 4625523170049384456

MojoGrimoire.Elab.wayAfter 15609349460763438007

MojoGrimoire.Elab.onlyRaised 5566960461557802301

MojoGrimoire.Elab.endsArgsAfter 8042180737362745034

MojoGrimoire.Elab.replacesNeeded 3960244768340940520

MojoGrimoire.Elab.endBlock 18181852921801930309

MojoGrimoire.Elab.withEdges 12043649692061667242

MojoGrimoire.Elab.sparingOld 1590673812516324106

MojoGrimoire.Elab.endsOldAtTop 1678641790261642585

MojoGrimoire.Elab.sparesField 7221405282009735848

MojoGrimoire.Elab.apartFromAll 8933419660603039279

MojoGrimoire.Elab.turned? 12221750748385040731

MojoGrimoire.Elab.endOnceRead 8329126274957673508
```
