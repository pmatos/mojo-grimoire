import VersoManual
import MojoGrimoire.Elab.Elaborate
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.Elaborate`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "ASAP elaboration: readable blocks" =>

:::moduleDocs
:::

Destruction as soon as possible: making each destruction explicit.

Mojo destroys a value right after its last use. The destruction of values makes those
points explicit. A control-flow edge can reach a slot before it has ever
held a value, and moving a field can leave a slot wholly empty. Their
`dropIfPresent` checks the slot before destroying it. Other last uses
require a live value. Execution destroys what a drop or a
`withDrops` names, and what remains when a function returns. A value is
destroyed:

- inside an expression, when an operation nested in it last uses the value:
  right after the operation reads it, for an operand passed by value, or
  right after the operation is done, for one passed by reference;
- right after the statement that last uses it otherwise, or right after the
  declaration or assignment that gives it when nothing uses it, even when
  that assignment destroys or consumes the old value, as in
  `s = s^.consume()`;
- at the start of a branch of an `if` that does not use it, when the test
  or the other branch does, and likewise at the start of a loop's body
  that does not use it, or right after the loop, when its test or the
  other path does;
- at the start of a function body, for a `var` parameter the body never
  uses, or a `mut` parameter it assigns before it reads it.

A `mut` parameter, `self` among them, is the caller's, which reads it once
the function returns: it is live at every exit, so only the old value that
an assignment replaces dies, at these points, as a local variable's does. An assignment of a value that a call,
a method call, an initializer or a copy builds in place, to an element or
through a reference bound with `ref`, ends the old value once the
operation's operands are read (`buildInPlace`), unless it reads by
reference a place that overlaps the old value, or one that holds it. When the operation at the top of an
assignment's value reads the old value where it is, not copied into a
`var` parameter, it dies with the values that the operation last uses,
before the store or at it (`storeSplit`).

A temporary origin argument of a call that returns a reference, whose
value is dropped, is a local variable of its own, declared where it is made
(`MojoGrimoire.Elab.tempBlock`), so it dies as one, as the last declared:
Mojo keeps it alive until the last use of the reference.
When that last use is the call in whose arguments it is made, it dies with
that call's temporaries instead, even at the top of a statement. A
subscript that Mojo reads late is such a temporary too: its hidden
variable is filled when its getter is read, once the arguments after it
are evaluated.

A value moved away with `^` is not destroyed: its new owner destroys it.
Nor is one that `p^.m(…)` gives to a method that takes `var self`. A
use of a reference bound with `ref` is a use of every value it may point
into, so those values live until its last use. Binding the reference is no
use of a bare or field place: a binding that nothing uses keeps no value
alive, so the place it merely locates dies at its previous last use. A
subscript or `q^` on the way is read, and keeps what it reads alive. A call that returns a
reference, passed by reference to an operation, uses the values it points
into the same way, so they live until that operation is done; read by
value, it uses them until the operation's operands are read, since Mojo
reads the reference only then, and those that die then are destroyed the
last declared first. An operand of a comparison of two arrays or two
lists is passed by reference. The value of a `return` uses
them until it is read.
A subscript of a struct that Mojo reads late uses the places among
its getter's arguments: they live until the operands are read, when the
getter is called, and the getter destroys what it last uses right after it,
but what a reference it returns points into (`MojoGrimoire.Elab.Late`),
also under `print`, before `print` writes. On the left of `and` or `or`, it is read as a
subscript of a struct with no setter is, once, as it is evaluated: Mojo reads it twice there, which Appendix A lists as a divergence.
Inside `__deinit__(deinit self)`, each field of `self` is destroyed on its own,
at the same points, so a field the body never uses is destroyed before the
body runs.

Only values of struct type, and lists and arrays of them, are dropped:
values of the other types of the core calculus have no destruction that can
be observed.
Several values destroyed at the same point are destroyed as Mojo
does: the parameters first, then what a call made, its temporaries
the last made first, then the local variables, each the last
declared first; the fields of `self` in
`__deinit__` in their order, and values read by value in the order they
are read. A parameter whose last use is the operation at the top of a
statement dies once the operation is done, before its temporaries, not
with the statement's other values. When a reference that the operation
returns may point into it, the statement reads that reference, so it dies
after the statement's other values, and so does a local variable the
reference may point into.

`MojoGrimoire.Elab.Operations` makes explicit the operations inside
expressions; this module makes explicit statements, blocks and bodies.

:::readable MojoGrimoire.Elab.topOperands MojoGrimoire.Elab.topDirect MojoGrimoire.Elab.topPlaces MojoGrimoire.Elab.topReads MojoGrimoire.Elab.topDrops MojoGrimoire.Elab.storeSplit MojoGrimoire.Elab.beforeStore MojoGrimoire.Elab.keptSlots MojoGrimoire.Elab.dropsAfter MojoGrimoire.Elab.elabAssign
*Definition: assignments.* In $`p = e`, the indices of $`p` are evaluated
before $`e`, and a value whose last use is one of them dies there, before
the value. The values that the operation at
the top of $`e` last uses die with the statement's other values, in the
order of the owned slots, but the ones a reference it returns may point
into, which the store reads: they die after the others, with the slots
that hold them (`keptSlots`, `dropsAfter`). A part that a dying slot
holds dies with it, whichever group it is in. When that operation reads the old value of
$`p` too, where it is, Mojo destroys it with them, not after them. It reads where they are the operands of an operator but `and` and
`or`, and those that a call or a method call takes by reference, the
receiver among them (`topOperands`); one it copies into a `var`
parameter dies once the operands are read, as before:

- the old value of a whole slot or of an assigned field, one of those
  operands or a place that one of them, a reference bound with `ref` or a
  call that returns a reference, may point into (`topReads`), not only
  read in an index, dies in the place of its slot among them, whether the
  statement destroys it or the operation does once done, and the new
  value, when it is not live after the statement, dies after them all, as
  does a variable that holds the assigned field and is not live after the
  statement, whole: its other parts stay live while the value is
  evaluated, even a parameter's. A variable that dies before the store,
  or that holds a slot a reference the operation returns may point into,
  dies where the other rules put it;
- the old value of another field, one of those operands (`topPlaces`),
  dies in the place of that field's slot, right after its variable, or
  first when the function does not own the variable, as `self` in
  `__init__`;
- the old value of an element of a list, or of what a reference bound with
  `ref` points to, which those operands, not their indices, or the
  references they return use (`topDirect`), dies when the new value is
  stored, after them all.

Those that die before the old value die once the value is read, before it
is stored (`beforeStore`), but those that a reference the operation
returns may point into, which the store reads through it; the store destroys the old value, unless the
operation did; the rest die after the statement. When the operation does
not read the old value, or only a nested one does, the values die after
the statement, as before. While the store writes a proper part, the
variable and the parts above it stay live, so the part's new value dies
where its variable does.
:::

:::readable MojoGrimoire.Elab.elabStmtLive MojoGrimoire.Elab.elabBlockLive MojoGrimoire.Elab.elabStmt MojoGrimoire.Elab.elabStmtLive_snd MojoGrimoire.Elab.elabBlock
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
  after those, as in Mojo; so is the value of the typed discard
  $`\_ : t = e`, which declares no slot;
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
  not live at the head (`tempsIn`), so it destroys them each time it runs;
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
:::

:::readable MojoGrimoire.Elab.elabBody MojoGrimoire.Elab.ownedParams MojoGrimoire.Elab.paramEnv MojoGrimoire.Elab.outResult MojoGrimoire.Elab.outResult_nil MojoGrimoire.Elab.skipEntry MojoGrimoire.Elab.elabFun
*Definition: function bodies.* A function owns its `var` and `mut`
parameters, the fields of its `deinit` parameters (`ownedSlots`), and its
local variables whose values are dropped, and the
`out` parameter that is its result, with the assigned parts of these: a
field that the body replaces dies at its own last use, before the variable
it belongs to. A `mut`
parameter, `self` among them, is kept for the caller, so only the old
value that an assignment replaces dies, at its last use; when several die at once,
the parameters die first, then the temporaries that a call borrows, then
the local variables, each the last declared first: the destruction of values knows which
owned slots are parameters, so that an operation destroys them before its
temporaries even at the top of a statement (`splitPost`). An assigned
part of a parameter is one of them, and so is a part of a parameter the
function does not own, such as a field of `self` in `__init__`. An owned parameter that its body does not use before it defines it is
dropped before the body runs, and so is an assigned part of a `var` or
`mut` parameter that the body replaces before any use; the `out` result is kept for the caller,
like a `mut` parameter, so only the value an assignment to it replaces
dies, at its last use (`outResult`); the entry drop of that slot is
skipped, since it holds an uninitialized blank on entry, which is no value
to destroy (`skipEntry`); the rest of the body is made explicit with the
kept slots live at its end. Each block tracks the references in its own scope. The body's temporaries are named first
(`tempBlock`): each hidden variable is a local variable declared where
its temporary is made, so a temporary dies with the values that die
where it does, as the one declared last, or, when it dies at the
call in whose arguments it is made, with that call's temporaries, the
last made first (`Elaborated.opAt`). A `deinit` parameter dies field by
field, as the `self` of a destructor does, and its fields that die at one
operation die in the order it reads them (`readBlock`).
:::

:::readable MojoGrimoire.Elab.elabDeinit
*Definition: destructors.* In `__deinit__(deinit self)` the fields of
`self` are slots of their own. Those whose values are dropped are owned on
entry, and die in their order when several die at once. So such a field
that the body never uses is destroyed before the body runs, and every
other one right after its own last use, as Mojo does. The body's
temporaries are named as in a function.
:::

:::readable MojoGrimoire.Elab.elabStruct MojoGrimoire.Elab.elabProgram
*Definition: programs.* A program is made explicit function by function:
every function, initializer, method and destructor. The initializers a struct declares before its last (`replacedInits`) are left as written: nothing runs them.
:::

```pins
MojoGrimoire.Elab.topOperands 1390056984433688101

MojoGrimoire.Elab.topDirect 12294493482128741904

MojoGrimoire.Elab.topPlaces 4280974565465525942

MojoGrimoire.Elab.topReads 13214528876908946725

MojoGrimoire.Elab.topDrops 4851830574869415382

MojoGrimoire.Elab.storeSplit 2017024249113179692

MojoGrimoire.Elab.beforeStore 12025026276773327148

MojoGrimoire.Elab.keptSlots 5228817198067561161

MojoGrimoire.Elab.dropsAfter 10868992731084789109

MojoGrimoire.Elab.elabAssign 9708105180083032806

MojoGrimoire.Elab.elabStmt 16170278818032574263

MojoGrimoire.Elab.elabBlockLive 10959688126310680809

MojoGrimoire.Elab.elabBlock 17302016011124808687

MojoGrimoire.Elab.elabBody 4811878298967502159

MojoGrimoire.Elab.ownedParams 5274301220578950193

MojoGrimoire.Elab.paramEnv 3932934514540831441

MojoGrimoire.Elab.outResult 7104727928106073074

MojoGrimoire.Elab.outResult_nil 474485785732775423

MojoGrimoire.Elab.skipEntry 8317558006584587012

MojoGrimoire.Elab.elabFun 16721910249102262643

MojoGrimoire.Elab.elabDeinit 4536404030387450771

MojoGrimoire.Elab.elabStruct 16292006726367650633

MojoGrimoire.Elab.elabProgram 551583899916934462

MojoGrimoire.Elab.elabStmtLive 6841377268761589188

MojoGrimoire.Elab.elabStmtLive_snd 4941703082564434782
```
