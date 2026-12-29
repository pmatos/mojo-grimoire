import VersoManual
import MojoGrimoire.Elab.Statements
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.Statements`
(ADR-2026-11-15-2030).
-/

#doc (Manual) "Statements and blocks: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.elabStmtLive MojoGrimoire.Elab.elabBlockLive MojoGrimoire.Elab.elabStmt MojoGrimoire.Elab.elabStmtLive_snd MojoGrimoire.Elab.elabBlock (pin := MojoGrimoire.Elab.elabIfWith) (pin := MojoGrimoire.Elab.elabLoopWith)
*Definition: the destruction of values.* Given the slots live after a statement:

- a simple statement's expressions are made explicit, and the statement is
  followed by the drops of the slots that die at it, given what its
  expressions destroy or consume; the operands of `print` are made explicit
  by `elabPrintArgs`. A `var` declaration that copies a value from a call
  that returns a reference keeps the slots the reference may point into
  until the copy, so they die after the statement's other values
  (`keptSlots`, `dropsAfter`). The value that an assignment to a whole slot
  replaces is not live after its expression, whether or not the new one
  is. For an element, `l[i] = e`, and through a reference bound with
  `ref`, the value of a call, a method call, an initializer or a copy that
  builds a dropped value is built in place (`buildInPlace`): the old value
  dies once the operation's operands are read, the last of what dies then.
  It dies when the new value is stored when the operation takes by
  reference a place that the element or reference may overlap, or one that
  holds it, or returns a reference, and when the value builds nothing in
  place. Where the old value dies
  among the values
  that the operation at the top of the value last uses is
  `elabAssign`'s. The operation at the top of $`\_ = e` is
  made explicit as a nested one, so it destroys what it last uses, and the discarded value dies
  after those, as in Mojo, but what a pointer or a view in the value points to
  outlives it; so is the value of the typed discard
  $`\_ : t = e`, which declares no slot. When that operation returns a
  reference, what the reference may point into dies after the other values. A
  call that is a statement of its own reads no reference, and `ref r = e` copies
  nothing (`Ctx.bound`), so there all of them die in one order;
- the test of an `if` is made explicit with the slots live at the start of
  either branch live after it, and each branch starts with the drops of
  the slots live before the `if` that the test neither moves, destroys nor
  consumes and that are not live at the start of the branch, among them
  the assigned parts that a slot dying at the start of either branch
  holds (`heldBy`): on the path where it dies, it destroys them, and on
  the other one they die at the start of the branch unless it uses them.
  These drops inspect the slot because it can already be empty on this path;
- the test of a `while` loop is made explicit with the slots live at the
  start of its body or after the loop live after it, as an `if` test is,
  so an operation in the test destroys a value whose last use it is, also
  when `and` or `or` skips the operand that uses it. As for an
  `if`, the body starts with the drops of the slots live at the loop's
  head that the test neither moves, destroys nor consumes, nor holds in a
  slot it destroys or consumes, and that are not
  live at the start of the body, such as one that a test `b.go`, a place,
  only reads and that the body assigns again before any use; the loop is
  followed by the drops of those that are dead after it. Both sets of
  drops are conditional on finding a value at run time. The body is
  made explicit with the slots live at the loop's head live at its end, since
  the next iteration may use them. The temporaries that the test makes are
  not live at the head (`tempsIn`), so it destroys them each time it runs,
  but those that a call that never returns in the body keeps (`keepBlock`).
  In the body, a `break` has the slots live after the loop live after it,
  and a `continue` those live at the loop's head, so what neither uses
  dies before it, as at the end of the body;
- a `break` or a `continue` gets no drops of its own;
- a `return` gets no drops of its own: its value is made explicit with
  only the kept slots live after it, and returning destroys whatever is
  still alive. When the value is a call that returns a reference, the
  owned slots it points into live until it is read, and die then, in the
  order of the owned slots, but the kept ones; a subscript read late keeps only those, its getter
  destroying what else it last uses.

A block passes the current scope forward through its statements. On the way
back it returns both the explicit suffix and the slots live on entry to
that suffix, which the preceding statement needs. A statement likewise
returns the slots live before it, those of `liveStmt`, with its explicit
form. A declaration with no value appears as written.
A while test that returns a Boolean reference keeps its origins until execution reads the Boolean. Either outgoing edge releases any origin
whose last use was the test.
A declared pointer reads nothing of what it may point to, so its declaration
keeps no slot until a copy.
:::

:::readable MojoGrimoire.Elab.elabStmtTree MojoGrimoire.Elab.elabBlockTree (pin := MojoGrimoire.Elab.elabLoopWith)
*Definition: destruction from the summaries.* A statement and a block are
made explicit as above, given the tree of the summaries of their liveness
(`treeStmt`): the slots live before a loop are read from its summary, not
found by walking its body again, so a loop nested in other loops is not
walked once for each of them. What the rest of a block assigns on every
path is found in one pass from the end of the block (`mustStep`), not by
walking the rest again at each statement. A statement without a block is
made explicit as above. Within the body, `break` uses the slots live
after the loop and `continue` those live at the head after removing
temporaries of the test. The same slots are live before each statement,
perhaps in another order. The explicit statements agree in every detail
(`elabStmtTree_live`).
:::

:::readable MojoGrimoire.Elab.elabBlockTree_must
*Theorem: what a block assigns, in one pass.* Making a block explicit also
finds, from the end of the block, what it assigns on every path, for any
summaries and any slots live after it (`mustStep_eq`).
:::

```pins
MojoGrimoire.Elab.elabStmt 4050089860297458436

MojoGrimoire.Elab.elabBlockLive 10772084298854879713

MojoGrimoire.Elab.elabBlock 16508067753363976873

MojoGrimoire.Elab.elabStmtLive 4701990722166626913

MojoGrimoire.Elab.elabStmtLive_snd 4941703082564434782

MojoGrimoire.Elab.elabStmtTree 4417756516709323844

MojoGrimoire.Elab.elabBlockTree 9902842994757552330

MojoGrimoire.Elab.elabIfWith 2657885980071922691

MojoGrimoire.Elab.elabLoopWith 2672664290769927923

MojoGrimoire.Elab.elabBlockTree_must 1443358883116668820
```
