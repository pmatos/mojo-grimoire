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

:::readable MojoGrimoire.Elab.OperandOrder MojoGrimoire.Elab.operandOrder MojoGrimoire.Elab.readAfter MojoGrimoire.Elab.afterRest MojoGrimoire.Elab.assigned
*Definition: calls that read their operands in another order.* A
reflected operator, such as `a + b` that calls `b.__radd__(a)`, reads its
right operand first. What a getter or a literal on its left reads lives
until the right operand is read (`afterRest`), and only a plain operand
on the right is read after them (`readAfter`). In
`q[i] = [...]` the literal is made explicit as the value of a declaration
is. It is built before anything in the index is read, so what the index
reads lives until after that, and nothing that the literal reads needs
to live any longer.
:::

```pins
MojoGrimoire.Elab.plainRank 12602428434517938740

MojoGrimoire.Elab.loadRank 14289449422727340755

MojoGrimoire.Elab.loadUses 614122755133288272

MojoGrimoire.Elab.laterLoadUses 3644563916089970316

MojoGrimoire.Elab.getterFirst 11904761539174317889

MojoGrimoire.Elab.firstLoadUses 425410279643738445

MojoGrimoire.Elab.secondLoadUses 17224881255032284923

MojoGrimoire.Elab.argLoads 18169664419379264593

MojoGrimoire.Elab.lateUses 1992672708096596675

MojoGrimoire.Elab.getterKeeps 13116772467589869269

MojoGrimoire.Elab.readAfter 14296100261293051790

MojoGrimoire.Elab.assigned 3472538659271155838

MojoGrimoire.Elab.OperandOrder 373905325063487478

MojoGrimoire.Elab.operandOrder 9992642939123793369

MojoGrimoire.Elab.afterRest 13091506697450076157
```
