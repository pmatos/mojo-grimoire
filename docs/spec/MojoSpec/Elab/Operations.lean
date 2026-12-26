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

The destruction of values returns, with each explicit expression or place,
the slots that the input uses, those that it transfers in whole or in part,
and those that the explicit form destroys. An operation or a subscript reads
them from its operands instead of walking the operands again, so that a
right-nested chain of operators, such as `a and (b or (a and …))` or
`k + (k + …)`, is made explicit in time linear in its depth, and so is a
chain of indices, such as `xs[xs[xs[i].copy()].copy()]`.

:::readable MojoGrimoire.Elab.elabExpr MojoGrimoire.Elab.elabOps MojoGrimoire.Elab.elabLate MojoGrimoire.Elab.elabWrapped MojoGrimoire.Elab.elabPlaceSum MojoGrimoire.Elab.elabPlace MojoGrimoire.Elab.elabPlaceSum_out
*Definition: elaborating expressions.* Each call, call of a value, method call, operator,
list literal, $`\mathsf{List}[u](e)` and `.copy()` is wrapped with what it
destroys, and its operands are made explicit in turn, each with the slots that the later
operands use, and the places of the subscripts read late before it, live
after it; a subscript read late passed `mut` keeps alive what it reads
(`mutHeld`), and a call that stores one back destroys what it last uses
itself, before the store, even at the top of a statement (`writesBack`);
what each store reads again lives until it (`backReads`), so such an
operand is made explicit with what the stores after it read live, and
destroys what it last uses itself in its own store. A function, a
method, a construction and a call of a value do so alike. What a pointer in
a new struct leads to is used by reference, so it outlives the construction (`elementModes`). A literal operand is built only once every operand is
evaluated, so its own wrapper keeps live only the places that the later
operands read at the operation's load (`argLoads`): the places it reads
and no later load uses die once it is built. Its elements are evaluated
in turn, though, as any operand is, so they are made explicit as the
arguments of a subscript read late are (`elabLate`), with what the later
operands use and the places of the operands read late before it live:
in `show([g.n + 1], bump(g))`, `g` outlives `g.n + 1`, since `bump`
changes it later, and in `show([g.n, g.n + 1], bump(g), k())`, where the
literal reads `g.n` once it is built, `g` dies then, after `k()`. A
literal loads its elements one by one, so what the elements before a
getter among them last use dies before that getter runs, both where the
literal stands and where it is an operand (`elementDrops`). Among
the elements of a literal that stands (`Ctx.inTurn`), an inner literal
is made explicit in its turn instead, as an operation of its own: what
it last uses dies once it is built, before the next element is
evaluated. An argument that its callee takes in its turn and calls or
builds then (`calledArgs`), a literal or a subscript read late, is
made explicit in its turn the same way, with what the later operands and
the operands read late before it use live: in `two(m[ys], s[m[ys]])`,
where the getter of `s` takes its index `ref`, the getter of `m` in the
index runs in its turn, before that of the first operand, which runs when
the operands are loaded, so `m` lives until then. The literal that a subscript assignment assigns is made
explicit as such a value is, while what the index reads lives
(`assigned`). An operand whose turn comes first is read before what those
of later turns read late (`OperandOrder.live`). A `var` argument
that is a transfer is not destroyed with the operands: the call moves it
once they are read (`transferredArgs`), and it stays live until then. A
subscript read late is read only
once every operand is evaluated: it is made explicit with the slots live
then, those of the subscripts read late after it, those that the
literals after it read (`lateUses`), and what a reference that its
getter returns points into (`getterKeeps`), so its getter destroys what it last uses right after it is called, while the places of
those read late before it, and what the later operands use, live as its
arguments are evaluated, in operand order. A marked element of an `Int`
is made explicit in the same way (`elabWrapped`), with its index as the
getter's argument, and keeps its wrapper, now with its drops; any other
wrapper in an expression is kept as it is.
Each operand receives the originals that its getters may release after
earlier copies. Those the getters no longer read die before the first
getter runs, even when it supplies an index or a literal element. Those
still needed by a getter die at their last use there. The enclosing
operation releases only the remaining originals.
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
operation. When it is skipped, a local value it would have consumed
dies as soon as the left operand decides the result, before either
branch of an `if` runs. Temporaries that the right operand would have
created need no cleanup.
The callee of a call of a value is its first operand, evaluated before
the arguments, which are passed by the conventions of its function type
(`valueModes`, `valueParams`). A method call never destroys the slot it
consumes, though it uses it, and its receiver is an operand only when the
call evaluates it (`receiverOperand`). The argument of $`\mathsf{List}[u](e)` is
used by reference, as that of `len`, so a value whose last use it is dies
once the new list is built. So is an operand of a comparison of two
arrays or two lists, a place or a call that returns a reference, which
the comparison reads by reference (`MojoGrimoire.Check.byRef`): what it last uses dies once the comparison is done.
A wrapped literal that is an operand of an operator other than
$`\mathsf{and}` and $`\mathsf{or}` destroys what it last uses once it is
read, before the operator is applied.

A temporary, $`\mathsf{temp}~x := e`, has its value $`e` made explicit with
the slots live once it is evaluated: the call it is passed to uses $`x` by
reference, as it uses a place, so $`x` dies with the values that the call
or the reference it returns last uses.

A call supplying a place keeps the returned location live while the
following fields and subscripts are selected. Its own operands can
release values at the call. The indices are made explicit together with what the place
uses, transfers and destroys (`elabPlaceSum`): each index first, then the
place it indexes, which keeps live what the index uses. `elabPlace` is the
explicit place alone, with the origins that are released after a store.

Making an expression explicit also gives the slots that the expression uses and those
that its explicit form destroys, built from those of its operands. The
later operands are made explicit first, so that an operand finds what those
after it use without walking them again. A short-circuiting operation
uses the transfer information from its right operand to place cleanup
on each path without traversing that operand again.
:::

:::readable MojoGrimoire.Elab.isPlace MojoGrimoire.Elab.isPlace_iff MojoGrimoire.Elab.indexEarly MojoGrimoire.Elab.indexExpr MojoGrimoire.Elab.indexEarlyOf MojoGrimoire.Elab.indexWrap
*Definition: the assigned index's own releases.* A place read is the only index that destroys nothing itself, so the slots whose last use it is are released once it is read (`indexEarly`), in a single wrapper before the subscript. When the integer setter loads its index after the value the wrapper carries only the read's own releases, and the outstanding ones travel separately (`indexExpr`). The same releases are found from what making the index explicit returns (`indexEarlyOf`), and wrapped around the index (`indexWrap`), without walking the index again.
:::

```pins
MojoGrimoire.Elab.elabExpr 12561132327772477692

MojoGrimoire.Elab.elabOps 3566722819792174857

MojoGrimoire.Elab.elabLate 6567201035791812927

MojoGrimoire.Elab.elabPlace 15757607715676115227

MojoGrimoire.Elab.isPlace 5352709649778755077

MojoGrimoire.Elab.isPlace_iff 17284057226910010098

MojoGrimoire.Elab.indexEarly 1630570200553447304

MojoGrimoire.Elab.indexExpr 2554315478989737301

MojoGrimoire.Elab.elabPlaceSum 11599526576707018295

MojoGrimoire.Elab.elabPlaceSum_out 3509641019497310761

MojoGrimoire.Elab.indexEarlyOf 17170696776920046844

MojoGrimoire.Elab.indexWrap 16098982410874755775

MojoGrimoire.Elab.elabWrapped 10290024608150457204
```
