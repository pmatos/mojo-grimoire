import VersoManual
import MojoGrimoire.Elab.Operations
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.Operations`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Elaborating operations: readable blocks" =>

:::moduleDocs
:::

Making destruction explicit in the operations of an expression: the drops that each
call, method call, operator, list literal, `List[u](e)` and `.copy()`
makes, given the slots live once it is evaluated, and those of a subscript
that Mojo reads late (`MojoGrimoire.Elab.Late`) and of a literal operand,
which is built once its operation reads its operands but whose elements are
evaluated in turn. `MojoGrimoire.Elab.Elaborate` makes explicit the
statements that hold them.

The destruction of values returns, with each explicit expression, the slots that the
expression uses, those that it transfers in whole or in part, and those
that the explicit form destroys. An operation reads
them from its operands instead of walking the operands again, so that a
right-nested chain of operators, such as `a and (b or (a and …))` or
`k + (k + …)`, is made explicit in time linear in its depth.

:::readable MojoGrimoire.Elab.droppedIn MojoGrimoire.Elab.droppedList
*Definition: what an explicit expression destroys.* The slots that the
drops of an explicit expression, or list of operands, name, at every
depth, also inside the argument of $`\mathsf{List}[u](e)`.
:::

:::readable MojoGrimoire.Elab.Elaborated MojoGrimoire.Elab.Elaborated.op MojoGrimoire.Elab.Elaborated.opAt
*Definition: the explicit form.* An explicit expression, or list of
operands, with the slots the input uses, the owners it transfers in whole or
in part, and the slots the explicit form destroys. An explicit operation is wrapped with what it
destroys once its operands are read and once it is done, the parameters
before the temporaries that a call borrows and the local variables after
them, and destroys those slots before the ones its operands destroy. At
the top of a statement, the local variables, and the parameters that a
reference it returns may point into, are left to the statement; those
parameters die after the statement's other values, once it has read the
reference. The hidden variables of the temporaries made in its operands
die with the temporaries that a call borrows, the last made first.
:::

:::readable MojoGrimoire.Elab.elabExpr MojoGrimoire.Elab.elabOps MojoGrimoire.Elab.elabLate MojoGrimoire.Elab.elabPlace
*Definition: elaborating expressions.* Each call, call of a value, method call, operator,
list literal, $`\mathsf{List}[u](e)` and `.copy()` is wrapped with what it
destroys, and its operands are made explicit in turn, each with the slots that the later
operands use, and the places of the subscripts read late before it, live
after it. A literal operand is built only once every operand is
evaluated, so its own wrapper keeps live only the places that the later
operands read at the operation's load (`argLoads`): the places it reads
and no later load uses die once it is built. Its elements are evaluated
in turn, though, as any operand is, so they are made explicit as the
arguments of a subscript read late are (`elabLate`), with what the later
operands use and the places of the operands read late before it live:
in `show([g.n + 1], bump(g))`, `g` outlives `g.n + 1`, since `bump`
changes it later, and in `show([g.n, g.n + 1], bump(g), k())`, where the
literal reads `g.n` once it is built, `g` dies then, after `k()`. A `var` argument
that is a transfer is not destroyed with the operands: the call moves it
once they are read (`transferredArgs`), and it stays live until then. A
subscript read late whose getter returns a value is read only
once every operand is evaluated: it is made explicit with the slots live
then and those of the subscripts read late after it, so its getter
destroys what it last uses right after it is called, while the places of
those read late before it, and what the later operands use, live as its
arguments are evaluated, in operand order.
On the left of `and` or `or`, a subscript read late is made explicit as a
call of its getter made as it is evaluated, as a subscript of a struct
with no setter is, so it destroys what its index last uses before its
getter is called; Mojo reads it again there, which Appendix A lists as a divergence. As the right operand, such a subscript keeps only what its
reference points into. Each subscript keeps its own temporary origins live until execution
loads the index. In the indices of a place, a slot whose last use is an
index dies there, once the index is evaluated: before the place is read,
and in an assigned place before the value; an index that is a bare place
read releases such a slot once the place is read, in a single wrapper
around it. The final index of an assignment to an integer element
is loaded after the right-hand side. On that path the assignment releases
the remaining origins after the store. When an index short-circuits
past a transfer, it destroys the surviving value at its last use.
A literal
$`[e]_{\mathsf{Int}}` has only its element made explicit: the operation that
reads it destroys what its element uses. The operation at the
top of a statement leaves the local variables that die once it is done to
the statement, as Mojo destroys a discarded result before those
values, but the hidden variables of the temporaries made in its operands; the parameters still die once it is done, before the temporaries
it borrows, but those that a reference it returns may point into,
which the statement reads afterwards. The right
operand of `and` and `or` may not run: made explicit with the slots live
after the operation, and those that a call of it returning a reference
points into (`opKeep`), it destroys what it uses once it is read when it
runs, and the operation destroys what it uses when it does not, before
what the left operand last uses, which dies once that is tested.
When the right operand runs, a value that it consumes dies in that
operation. When it is skipped, temporaries that it would have created
need no cleanup.
The callee of a call of a value is its first operand, evaluated before
the arguments, which are passed by the conventions of its function type
(`valueModes`, `valueParams`). A method call never destroys the slot it
consumes, though it uses it. The argument of $`\mathsf{List}[u](e)` is
used by reference, as that of `len`, so a value whose last use it is dies
once the new list is built. So is an operand of a comparison of two
arrays or two lists, a place or a call that returns a reference, which
the comparison reads by reference (`MojoGrimoire.Check.byRef`): what it last uses dies once the comparison is done.

A temporary, $`\mathsf{temp}~x := e`, has its value $`e` made explicit with
the slots live once it is evaluated: the call it is passed to uses $`x` by
reference, as it uses a place, so $`x` dies with the values that the call
or the reference it returns last uses.

Making an expression explicit also gives the slots that the expression uses and those
that its explicit form destroys, built from those of its operands. The
later operands are made explicit first, so that an operand finds what those
after it use without walking them again. A short-circuiting operation
uses the transfer information from its right operand to place cleanup
on each path without traversing that operand again.
:::

:::readable MojoGrimoire.Elab.droppedIn_withDropsOf
*Lemma.* An operation that the destruction of values wraps destroys what its wrapper
names, then what its operands destroy.
:::

:::readable MojoGrimoire.Elab.elabExpr_uses MojoGrimoire.Elab.elabOps_uses MojoGrimoire.Elab.elabLate_uses MojoGrimoire.Elab.elabExpr_dropped MojoGrimoire.Elab.elabOps_dropped MojoGrimoire.Elab.elabLate_dropped
*Lemma: the destruction of values finds uses and drops.* The slots that the explicit form
gives as used are those that the expression, or list of operands, uses,
and the slots it gives as destroyed are those that its explicit form
destroys. So each operation decides its drops as it would by walking its
operands again, and a right-nested chain of operators, such as
$`a\ \mathsf{and}\ (b\ \mathsf{or}\ \ldots)` or $`k + (k + \ldots)`, is made explicit
in time linear in its depth. The proofs are by mutual induction on
expressions and lists of them.
:::

:::readable MojoGrimoire.Elab.isPlace MojoGrimoire.Elab.isPlace_iff MojoGrimoire.Elab.indexEarly MojoGrimoire.Elab.indexExpr
*Definition: the assigned index's own releases.* A place read is the only index that destroys nothing itself, so the slots whose last use it is are released once it is read (`indexEarly`), in a single wrapper before the subscript. When the integer setter loads its index after the value the wrapper carries only the read's own releases, and the outstanding ones travel separately (`indexExpr`).
:::

```pins
MojoGrimoire.Elab.droppedIn 14384944964625571009

MojoGrimoire.Elab.droppedList 15373149855560703649

MojoGrimoire.Elab.Elaborated 866661503174140629

MojoGrimoire.Elab.Elaborated.op 1829454639604676203

MojoGrimoire.Elab.Elaborated.opAt 4816382950314212698

MojoGrimoire.Elab.elabExpr 12391990061805121682

MojoGrimoire.Elab.elabOps 17096482956353151537

MojoGrimoire.Elab.elabLate 11754822626351970951

MojoGrimoire.Elab.elabPlace 4037280968894401404

MojoGrimoire.Elab.droppedIn_withDropsOf 4874657960795735325

MojoGrimoire.Elab.elabExpr_uses 8162165255878037659

MojoGrimoire.Elab.elabOps_uses 1615619215701457683

MojoGrimoire.Elab.elabLate_uses 8987764869510838580

MojoGrimoire.Elab.elabExpr_dropped 9690294213223062764

MojoGrimoire.Elab.elabOps_dropped 12706862732072287816

MojoGrimoire.Elab.elabLate_dropped 885185674220966525

MojoGrimoire.Elab.isPlace 10151373798584399529

MojoGrimoire.Elab.isPlace_iff 17284057226910010098

MojoGrimoire.Elab.indexEarly 17932030387998760168

MojoGrimoire.Elab.indexExpr 8155627077838371348
```
