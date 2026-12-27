import VersoManual
import MojoGrimoire.Elab.LoadUses
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What the operands read at their load" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.plainRank MojoGrimoire.Elab.loadRank MojoGrimoire.Elab.loadUses MojoGrimoire.Elab.laterLoadUses MojoGrimoire.Elab.getterFirst MojoGrimoire.Elab.firstLoadUses MojoGrimoire.Elab.secondLoadUses MojoGrimoire.Elab.argLoads MojoGrimoire.Elab.lateUses MojoGrimoire.Elab.getterKeeps MojoGrimoire.Elab.referents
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
lives until the operation is done (`getterKeeps`). An index that returns a reference
is read at once, so what the reference points into dies then (`referents`): in
`xs[at(w)] = f(v)` the value `w` dies before `f` is called.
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
MojoGrimoire.Elab.plainRank 7310356864388388690

MojoGrimoire.Elab.loadRank 11685717903363981190

MojoGrimoire.Elab.loadUses 16419765618060669042

MojoGrimoire.Elab.laterLoadUses 15634706422166738138

MojoGrimoire.Elab.getterFirst 12929953222070112498

MojoGrimoire.Elab.firstLoadUses 9582826748984319168

MojoGrimoire.Elab.secondLoadUses 5994198585241969838

MojoGrimoire.Elab.argLoads 5070603524212814651

MojoGrimoire.Elab.lateUses 14150078603755519959

MojoGrimoire.Elab.getterKeeps 3039015631483617469

MojoGrimoire.Elab.readAfter 5216229392418204599

MojoGrimoire.Elab.assigned 2222440023516411142

MojoGrimoire.Elab.OperandOrder 8252811658395668614

MojoGrimoire.Elab.operandOrder 7941329901040969979

MojoGrimoire.Elab.mutUse 11726754918229531429

MojoGrimoire.Elab.mutHeld 14633612386183055118

MojoGrimoire.Elab.writesBack 6219152165697123943

MojoGrimoire.Elab.backArg 539688121348172684

MojoGrimoire.Elab.rereads 627604950309780134

MojoGrimoire.Elab.rereadIndices 5428016798863088261

MojoGrimoire.Elab.rereadsList 8720694364914324453

MojoGrimoire.Elab.backReads 11849447088146565755

MojoGrimoire.Elab.backUses 15556298701993038259

MojoGrimoire.Elab.backLive 10508079624185250913

MojoGrimoire.Elab.OperandOrder.assigns 15574917368383642266

MojoGrimoire.Elab.OperandOrder.past 8104065501292217351

MojoGrimoire.Elab.OperandOrder.live 18372143463585879591

MojoGrimoire.Elab.referents 8785764844408642931
```
