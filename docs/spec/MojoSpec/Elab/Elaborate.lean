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

:::moduleDocs (fingerprint := "11508381945734497210")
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
an assignment replaces dies, at these points, as a local variable's does. An assignment through a reference bound with `ref` of the value of a call
that builds in place ends the old value once the call's operands are read
(`throughRef`), unless the call reads by reference a place that overlaps
the place the reference points into. When the operation at the top of an
assignment's value reads the old value where it is, not copied into a
`var` parameter, it dies with the values that the operation last uses,
before the store or at it (`storeSplit`).

A temporary origin argument of a call that returns a reference, whose
value is dropped, is a local variable of its own, declared where it is made
(`MojoGrimoire.Elab.tempBlock`), so it dies as one, as the last declared:
Mojo keeps it alive until the last use of the reference.
When that last use is the call in whose arguments it is made, it dies with
that call's temporaries instead, even at the top of a statement.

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
with the statement's other values, unless a reference that the
operation returns may point into it.

`MojoGrimoire.Elab.Operations` makes explicit the operations inside
expressions; this module makes explicit statements, blocks and bodies.

:::readable MojoGrimoire.Elab.elabPrintOps MojoGrimoire.Elab.elabPrintArgs (fingerprint := "9395866316684183240")
*Definition: the operands of print.* `print` reads its operands once every
operand is evaluated, and a place operand lives until it is done: each
operand is made explicit with the slots live after `print`, those of its
place operands and those that the later operands use live after it. The
places a literal operand reads are read when `print` reads it, so every
other operand keeps the places of the literals before and after it alive
until then, and the places the literal itself reads and no later read
uses die once it is built, before `print` writes. A
subscript that Mojo reads late calls its getter when `print` reads it, so
it is made explicit with only the slots live once `print` has read its
operands, and those of the subscripts read after it: what its getter last
uses dies right after the getter, before `print` writes, and every other
operand keeps the getter's places alive until then, as the places of the
getters before it, and what the later operands use, live as its arguments
are evaluated.
:::

:::readable MojoGrimoire.Elab.byRefOf MojoGrimoire.Elab.borrowOf MojoGrimoire.Elab.borrowArgs MojoGrimoire.Elab.byRefPlaces MojoGrimoire.Elab.buildPlaces MojoGrimoire.Elab.addPre MojoGrimoire.Elab.throughRef (fingerprint := "9535776135761404402")
*Definition: values built in place.* Mojo builds the value of a
call in the place it is assigned to. Through a reference bound with `ref`,
$`r = e`, when $`e` is a call, a method call or an initializer that builds
a dropped value, the old value that $`r` points to dies once the operands
that $`e` reads are read, before it runs, after
what else dies then: the operation gets $`r` last among the places it
destroys once its operands are read. That is so unless $`e` reads by
reference a place that $`r` may point into, or a place that holds one,
among the places of its operands and the references they return
(`byRefOf`, `byRefPlaces`, `buildPlaces`): then the old value dies when the
new value is stored, as it does when the operation returns a reference and
when $`e` builds no dropped value. Two places are read as one when one is
the other, a part of it, or a place that holds it, unless a field name
tells them apart at the same depth; elements are compared by their place,
not their index, since two indices may agree at run time (`apartPlaces`).
So $`r = p.a` followed by $`f(p.b)` builds in place, while $`f(p.a)`,
$`f(p)` and $`l[0]` followed by $`f(l[1])` end the old value when the new
one is stored.
:::

:::readable MojoGrimoire.Elab.refOperands MojoGrimoire.Elab.topOperands MojoGrimoire.Elab.topDirect MojoGrimoire.Elab.topPlaces MojoGrimoire.Elab.topDrops MojoGrimoire.Elab.storeSplit MojoGrimoire.Elab.beforeStore MojoGrimoire.Elab.elabAssign (fingerprint := "353696765437058488")
*Definition: assignments.* In $`p = e`, the values that the operation at
the top of $`e` last uses die with the statement's other values, in the
order of the owned slots. When that operation reads the old value of
$`p` too, where it is, Mojo destroys it with them, not after them. It reads where they are the operands of an operator but `and` and
`or`, and those that a call or a method call takes by reference, the
receiver among them (`topOperands`); one it copies into a `var`
parameter dies once the operands are read, as before:

- the old value of a whole slot, one of those operands (`topPlaces`), not
  only read in an index, dies in the place of its slot among them,
  whether the statement destroys it or the operation does once done, and
  the new value, when it is not live after the statement, dies after them
  all;
- the old value of a field, one of those operands (`topPlaces`), dies in
  the place of its variable, or first when the function does not own the
  variable, as `self` in `__init__`;
- the old value of an element of a list, or of what a reference bound with
  `ref` points to, which those operands, not their indices, or the
  references they return use (`topDirect`), dies when the new value is
  stored, after them all.

Those that die before the old value die once the value is read, before it
is stored (`beforeStore`), but those that a reference the operation
returns may point into, which the store reads through it; the store destroys the old value, unless the
operation did; the rest die after the statement. When the operation does
not read the old value, or only a nested one does, the values die after
the statement, as before.
:::

:::readable MojoGrimoire.Elab.elabReturn MojoGrimoire.Elab.elabStmt MojoGrimoire.Elab.elabBlockLive MojoGrimoire.Elab.elabBlock (fingerprint := "7928677076703321955")
*Definition: the destruction of values.* Given the slots live after a statement:

- a simple statement's expressions are made explicit, and the statement is
  followed by the drops of the slots that die at it, given what its
  expressions destroy or consume; the operands of `print` are made explicit
  by `elabPrintArgs`. The value that an assignment to a whole slot
  replaces is not live after its expression, whether or not the new one
  is. Through a reference bound with `ref`, the value of a call that
  returns a value is built in place (`throughRef`): the old value dies once the operation's
  operands are read, the last of what dies then. It dies when the new
  value is stored when the operation takes by reference a place that the
  reference may point into, or one that holds it, or returns a reference,
  and when the value builds nothing in place. Where the old value dies
  among the values
  that the operation at the top of the value last uses is
  `elabAssign`'s. The operation at the top of $`\_ = e` is
  made explicit as a nested one, so it destroys what it last uses, and the discarded value dies
  after those, as in Mojo;
- the test of an `if` is made explicit with the slots live at the start of
  either branch live after it, and each branch starts with the drops of
  the slots live before the `if` that the test neither moves, destroys nor
  consumes and that are not live at the start of the branch. These drops
  inspect the slot because it can already be empty on this path;
- the test of a `while` loop is made explicit with the slots live at the
  start of its body or after the loop live after it, as an `if` test is,
  so an operation in the test destroys a value whose last use it is, also
  when `and` or `or` skips the operand that uses it. As for an
  `if`, the body starts with the drops of the slots live at the loop's
  head that the test neither moves, destroys nor consumes and that are not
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
that suffix, which the preceding statement needs. A declaration with no
value appears as written.
A while test that returns a Boolean reference keeps its origins until execution reads the Boolean. Either outgoing edge releases any origin
whose last use was the test.
:::

:::readable MojoGrimoire.Elab.elabBody MojoGrimoire.Elab.ownedParams MojoGrimoire.Elab.paramEnv MojoGrimoire.Elab.elabFun (fingerprint := "15238539061601133074")
*Definition: function bodies.* A function owns its `var` and `mut`
parameters and its local variables whose values are dropped; a `mut`
parameter, `self` among them, is kept for the caller, so only the old
value that an assignment replaces dies, at its last use; when several die at once,
the parameters die first, then the temporaries that a call borrows, then
the local variables, each the last declared first: the destruction of values knows which
owned slots are parameters, so that an operation destroys them before its
temporaries even at the top of a statement (`splitPost`). An owned parameter that its body does not use before it defines it is
dropped before the body runs; the rest of the body is made explicit with the
kept slots live at its end. Each block tracks the references in its own scope. The body's temporaries are named first
(`tempBlock`): each hidden variable is a local variable declared where
its temporary is made, so a temporary dies with the values that die
where it does, as the one declared last, or, when it dies at the
call in whose arguments it is made, with that call's temporaries, the
last made first (`Elaborated.opAt`).
:::

:::readable MojoGrimoire.Elab.elabDeinit (fingerprint := "6245528832391791911")
*Definition: destructors.* In `__deinit__(deinit self)` the fields of
`self` are slots of their own. Those whose values are dropped are owned on
entry, and die in their order when several die at once. So such a field
that the body never uses is destroyed before the body runs, and every
other one right after its own last use, as Mojo does. The body's
temporaries are named as in a function.
:::

:::readable MojoGrimoire.Elab.elabStruct MojoGrimoire.Elab.elabProgram (fingerprint := "5281188126600842730")
*Definition: programs.* A program is made explicit function by function:
every function, initializer, method and destructor. The initializers a struct declares before its last (`replacedInits`) are left as written: nothing runs them.
:::
