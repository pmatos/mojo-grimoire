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

:::moduleDocs (fingerprint := "5643152972630107091")
:::

:::readable MojoGrimoire.Elab.elabPrintOps MojoGrimoire.Elab.elabPrintArgs (fingerprint := "17802690047684658857")
*Definition: the operands of print.* `print` reads its operands once every
operand is evaluated, and a place operand lives until it is done: each
operand is elaborated with the slots live after `print`, those of its
place operands and those that the later operands use live after it. A
subscript that Mojo reads late calls its getter when `print` reads it, so
it is elaborated with only the slots live once `print` has read its
operands, and those of the subscripts read after it: what its getter last
uses dies right after the getter, before `print` writes, and every other
operand keeps the getter's places alive until then, as the places of the
getters before it, and what the later operands use, live as its arguments
are evaluated (#191).
:::

:::readable MojoGrimoire.Elab.byRefOf MojoGrimoire.Elab.addPre MojoGrimoire.Elab.throughRef (fingerprint := "2041553738960503498")
*Definition: values built in place.* The compiler builds the value of a
call in the place it is assigned to. Through a reference bound with `ref`,
$`r = e`, when $`e` calls a function, a method or an initializer that
returns a value that is dropped, not a reference, the old value that $`r`
points to dies once the call's operands are read, before it runs, after
what else dies then: the call's operation gets $`r` last among the places
it destroys once its operands are read (#251). When the call takes by
reference a slot that $`r` may point into, among the places of its
operands and the references they return (`byRefOf`), or returns a
reference, or $`e` is no call, the old value dies when the new value is
stored, as in the interpreter's assignment.
:::

:::readable MojoGrimoire.Elab.refOperands MojoGrimoire.Elab.topOperands MojoGrimoire.Elab.topDirect MojoGrimoire.Elab.topPlaces MojoGrimoire.Elab.topDrops MojoGrimoire.Elab.storeSplit MojoGrimoire.Elab.beforeStore MojoGrimoire.Elab.elabAssign (fingerprint := "4879985382737946994")
*Definition: assignments.* In $`p = e`, the values that the operation at
the top of $`e` last uses die with the statement's other values, in the
order of the owned slots. When that operation reads the old value of
$`p` too, where it is, the compiler destroys it with them, not after them
(#252). It reads where they are the operands of an operator but `and` and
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
*Definition: elaboration.* Given the slots live after a statement:

- a simple statement's expressions are elaborated, and the statement is
  followed by the drops of the slots that die at it, given what its
  expressions destroy or consume; the operands of `print` are elaborated
  by `elabPrintArgs`. The value that an assignment to a whole slot
  replaces is not live after its expression, whether or not the new one
  is. Through a reference bound with `ref`, the value of a call that
  returns a value is built in place (`throughRef`, #251): the old value
  dies once the call's operands are read, the last of what dies then. It
  dies when the new value is stored when the call takes by reference a
  value that the reference may point into or returns a reference, and
  when the value is no call. Where the old value dies among the values
  that the operation at the top of the value last uses is
  `elabAssign`'s (#252). The operation at the top of $`\_ = e` is
  elaborated as a nested one, so it destroys what it last uses, and the discarded value dies
  after those, as in the compiler (#250);
- the test of an `if` is elaborated with the slots live at the start of
  either branch live after it, and each branch starts with the drops of
  the slots live before the `if` that the test neither moves, destroys nor
  consumes and that are not live at the start of the branch. These drops
  inspect the slot because it can already be empty on this path;
- the test of a `while` loop is elaborated with the slots live at the
  start of its body or after the loop live after it, as an `if` test is,
  so an operation in the test destroys a value whose last use it is, also
  when `and` or `or` skips the operand that uses it (#272). As for an
  `if`, the body starts with the drops of the slots live at the loop's
  head that the test neither moves, destroys nor consumes and that are not
  live at the start of the body, such as one that a test `b.go`, a place,
  only reads and that the body assigns again before any use; the loop is
  followed by the drops of those that are dead after it. Both sets of
  drops are conditional on finding a value at run time. The body is
  elaborated with the slots live at the loop's head live at its end, since
  the next iteration may use them. The temporaries that the test makes are
  not live at the head (`tempsIn`), so it destroys them each time it runs;
- a `return` gets no drops of its own: its value is elaborated with
  only the kept slots live after it, and returning destroys whatever is
  still alive. When the value is a call that returns a reference, the
  owned slots it points into live until it is read, and die then, in the
  order of the owned slots, but the kept ones; a subscript read late keeps only those, its getter
  destroying what else it last uses (#191).

A block passes the current scope forward through its statements. On the way
back it returns both the elaborated suffix and the slots live on entry to
that suffix, which the preceding statement needs. A declaration with no
value appears as written.
A while test that returns a Boolean reference keeps its origins until the
interpreter reads the Boolean. Either outgoing edge releases any origin
whose last use was the test.
:::

:::readable MojoGrimoire.Elab.elabBody MojoGrimoire.Elab.ownedParams MojoGrimoire.Elab.paramEnv MojoGrimoire.Elab.elabFun (fingerprint := "15238539061601133074")
*Definition: function bodies.* A function owns its `var` and `mut`
parameters and its local variables whose values are dropped; a `mut`
parameter, `self` among them, is kept for the caller, so only the old
value that an assignment replaces dies, at its last use (#251); when several die at once,
the parameters die first, then the temporaries that a call borrows, then
the local variables, each the last declared first: elaboration knows which
owned slots are parameters, so that an operation destroys them before its
temporaries even at the top of a statement (`splitPost`, #407). An owned parameter that its body does not use before it defines it is
dropped before the body runs; the rest of the body is elaborated with the
kept slots live at its end. Each block tracks the references in its own scope. The body's temporaries are named first
(`tempBlock`): each hidden variable is a local variable declared where
its temporary is made, so a temporary dies with the values that die
where it does, as the one declared last (#80), or, when it dies at the
call in whose arguments it is made, with that call's temporaries, the
last made first (`Elaborated.opAt`, #199).
:::

:::readable MojoGrimoire.Elab.elabDeinit (fingerprint := "6245528832391791911")
*Definition: destructors.* In `__deinit__(deinit self)` the fields of
`self` are slots of their own. Those whose values are dropped are owned on
entry, and die in their order when several die at once. So such a field
that the body never uses is destroyed before the body runs, and every
other one right after its own last use, as the compiler does. The body's
temporaries are named as in a function.
:::

:::readable MojoGrimoire.Elab.elabStruct MojoGrimoire.Elab.elabProgram (fingerprint := "6862667628672580624")
*Definition: programs.* A program is elaborated function by function:
every function, initializer, method and destructor. The initializers a struct declares before its last (`replacedInits`) are left as parsed: nothing runs them.
:::
