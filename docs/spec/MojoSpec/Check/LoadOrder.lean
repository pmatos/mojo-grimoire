import VersoManual
import MojoGrimoire.Check.LoadOrder
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The order of operand loads" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.getterOperand MojoGrimoire.Check.literalOperand
An operand with a deferred getter is loaded after every operand is evaluated, and so is a literal that contains one. A literal is built then too, and reads its elements' places then. A literal of one `Int` is its element, and is loaded as that element is.
:::

:::readable MojoGrimoire.Check.LoadOrder MojoGrimoire.Check.LoadOrder.param MojoGrimoire.Check.LoadOrder.rank MojoGrimoire.Check.callLoadOrder
An ordinary call first copies the non-getter values passed to `var` parameters. A fieldwise construction first copies non-getter operands into struct fields. Both then load the deferred getters and build the literals, in argument
order, followed by the other operands. So `show([g.n], w[g.n])` builds its
literal before it calls the getter of `w`. A one-element literal of `Int`
is loaded as its element is, and retains its getter as any literal does.
When a call borrows it through a named temporary, that cell is filled at
load. A call or `print` keeps a wrapped literal pending and releases
its places after loading its getters. A binary operation or a literal
loads a wrapped operand in the same order, releasing the wrapper's
places after its getters. The element order records the direct moves
of the enclosing operation and the literal. Their places have already
been checked against changes made while evaluating the operands. In
`print([b[0]], w[g.n], b^)` the getter still releases what it last uses.
The load of `b[0]` precedes the move of `b`, so it never reads the
empty location left by that move.
:::

```pins
MojoGrimoire.Check.getterOperand 15276787338121427754

MojoGrimoire.Check.literalOperand 2335455943299175444

MojoGrimoire.Check.LoadOrder 10348584991150669485

MojoGrimoire.Check.LoadOrder.param 6259513587203259507

MojoGrimoire.Check.LoadOrder.rank 17719529406526931497

MojoGrimoire.Check.callLoadOrder 9651607826261843126
```
