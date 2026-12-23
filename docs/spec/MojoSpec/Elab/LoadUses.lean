import VersoManual
import MojoGrimoire.Elab.LoadUses
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What the operands read at their load" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.plainRank MojoGrimoire.Elab.loadRank MojoGrimoire.Elab.loadUses MojoGrimoire.Elab.laterLoadUses MojoGrimoire.Elab.getterFirst MojoGrimoire.Elab.firstLoadUses MojoGrimoire.Elab.secondLoadUses MojoGrimoire.Elab.argLoads MojoGrimoire.Elab.lateUses MojoGrimoire.Elab.getterKeeps
*Definition: the order of the reads.* `loadRank` orders the reads of an
operation's operands: the getters and the literals first, in
operand order, the other operands next, and the transfers last. A
literal of one $`\mathsf{Int}` counts as its element (`plainRank`), and
`loadUses` gives the places each operand reads at load.
A place that a literal last reads dies once it is built, unless an
operand read after it uses the place too (`laterLoadUses`, `argLoads`).
The first operand of an operator keeps its own places until it is read,
also where the second is read before it (`firstLoadUses`). So in
`[x.n, 8] == x[0]`, where `x[0]` is a subscript read late, the getter is
called before the literal on its left is built (`getterFirst`), and `x`
lives until then; so is it before a literal of one $`\mathsf{Int}`, whose
element then keeps only what it reads itself. The places read by the getters called after a getter,
and by the literals built after it, live through its call (`lateUses`).
When the getter returns a reference, what the reference points into
lives until the operation is done (`getterKeeps`).
:::

:::readable MojoGrimoire.Elab.mutUse MojoGrimoire.Elab.mutHeld MojoGrimoire.Elab.backArg MojoGrimoire.Elab.writesBack MojoGrimoire.Elab.rereads MojoGrimoire.Elab.rereadIndices MojoGrimoire.Elab.rereadsList MojoGrimoire.Elab.backReads MojoGrimoire.Elab.backUses MojoGrimoire.Elab.backLive
*Definition: what a subscript passed `mut` reads.* A subscript read late
passed `mut`, an element of an `Int` among them, is a temporary that the
call changes. Its getter is called in its turn among the plain places,
after the getters of the operands after it, so what its getter reads
lives until then. When the temporary is stored back once the call is
done, its index is read again, and what it last uses dies then, as its
own drops say, so the call holds nothing more for it. A getter that
returns a reference through a `mut` or `ref` `self` gives the element
itself, and nothing is stored back (`MojoGrimoire.Check.refElement`):
then only what its own operands read late lives until it is called
(`mutUse`), and the rest dies once its operands are read. So in
`inc(t[e.v], 1)`, `e` dies before the getter of `t` is called. A call
that stores such a temporary back destroys what it last uses itself,
before the store, even at the top of a statement (`writesBack`).

What the store reads again, the places that the index reads, with those
that the getters of subscripts read late take, at any depth, but not
those of any other call, which runs once (`rereads`, `backReads`), lives
until the store, even when
another argument reads it last (`backUses`): in `inc(u[d.v], d)`, `d`
dies in the store, after the call's own drops, and in `eat(n[u.n], u)`,
where `eat` takes its second parameter `var`, `u` is copied. The last
argument is stored back first, so what the stores of the arguments
before it read lives through its store too (`backLive`).
:::

:::readable MojoGrimoire.Elab.OperandOrder MojoGrimoire.Elab.operandOrder MojoGrimoire.Elab.readAfter MojoGrimoire.Elab.OperandOrder.assigns MojoGrimoire.Elab.OperandOrder.past MojoGrimoire.Elab.OperandOrder.live MojoGrimoire.Elab.assigned
*Definition: calls that read their operands in another order.* The operands
of a reflected operator, such as `a + b` that calls `b.__radd__(a)`, and
those of a call whose arguments are given by keyword in another order than
that of the parameters, have turns: a later one in the text may be read
first. What a getter or a literal reads lives until the operands before it
in the text whose turns are later are read (`OperandOrder.live`), and of the
operands after it, only a plain one or one of a later turn is read after it
(`readAfter`). In
`q[i] = [...]` the literal is made explicit as the value of a declaration
is. It is built before anything in the index is read, so what the index
reads lives until after that, and nothing that the literal reads needs
to live any longer.
:::

```pins
MojoGrimoire.Elab.plainRank 15994849921614783511

MojoGrimoire.Elab.loadRank 2945623538105210169

MojoGrimoire.Elab.loadUses 2639045827608664344

MojoGrimoire.Elab.laterLoadUses 3644563916089970316

MojoGrimoire.Elab.getterFirst 5808918121299464397

MojoGrimoire.Elab.firstLoadUses 425410279643738445

MojoGrimoire.Elab.secondLoadUses 17224881255032284923

MojoGrimoire.Elab.argLoads 18169664419379264593

MojoGrimoire.Elab.lateUses 1992672708096596675

MojoGrimoire.Elab.getterKeeps 13116772467589869269

MojoGrimoire.Elab.readAfter 1796380024504011284

MojoGrimoire.Elab.assigned 7068975025723666820

MojoGrimoire.Elab.OperandOrder 8252811658395668614

MojoGrimoire.Elab.operandOrder 8085322547418722876

MojoGrimoire.Elab.mutUse 17402208595470236463

MojoGrimoire.Elab.mutHeld 7572724420753023518

MojoGrimoire.Elab.writesBack 186492593168986449

MojoGrimoire.Elab.backArg 15968920995547114142

MojoGrimoire.Elab.rereads 11255945903627540844

MojoGrimoire.Elab.rereadIndices 10469077170081865465

MojoGrimoire.Elab.rereadsList 1906979724330234845

MojoGrimoire.Elab.backReads 14023360694608032426

MojoGrimoire.Elab.backUses 9062157325513455177

MojoGrimoire.Elab.backLive 1138019186009632312

MojoGrimoire.Elab.OperandOrder.assigns 15563092099955111947

MojoGrimoire.Elab.OperandOrder.past 4804621913060102892

MojoGrimoire.Elab.OperandOrder.live 5499304419071982038
```
