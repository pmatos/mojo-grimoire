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

A protected body keeps the values its handler or cleanup can still
read. On normal completion, a value kept only for a handler dies as
control passes the handler. On a raise, a value that was last used
in the protected body and is still present dies before the handler
starts, unless the handler or a later statement can still read it.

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
declared first. Fields of one `deinit` parameter, including `self` in a
destructor, die in the order the operation reads them. Values read by
value die in the order they are read. A parameter whose last use is the operation at the top of a
statement dies once the operation is done, before its temporaries, not
with the statement's other values. When a reference that the operation
returns may point into it, the statement reads that reference, so it dies
after the statement's other values, and so does a local variable the
reference may point into.

`MojoGrimoire.Elab.Operations` makes explicit the operations inside
expressions and `MojoGrimoire.Elab.Assign` assignments; this module makes
explicit statements, blocks and bodies.

:::readable MojoGrimoire.Elab.elabIfWith MojoGrimoire.Elab.elabLoopWith
*Definition: branch and loop completion.* A branch combines the live slots
of its two arms, makes the condition's destruction explicit, and releases
values on each edge in ownership order. A protected body also keeps the
values its handler or cleanup can read. On the path that completes a
protected body, a value needed only by its handler dies right after the
body's last statement that may raise (`tryEarly`), or else when the body
completes. On a raise, any value
that remains in a slot needed only by the protected body dies before
the handler begins. Both releases skip slots that are already empty.

A loop excludes temporaries of its test from the next iteration's live
slots. Its body uses its own destinations for `break` and `continue`.
A Boolean reference returned by the test keeps its origins until the
Boolean is read; the outgoing edges then release origins whose last use
was that test. Values already consumed, destroyed or moved by the test
are not destroyed again along those edges.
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
  not live at the head (`tempsIn`), so it destroys them each time it runs.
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
:::

:::readable MojoGrimoire.Elab.flatWrites MojoGrimoire.Elab.flatBlock_eq MojoGrimoire.Elab.elabFlat MojoGrimoire.Elab.elabBlockTree_eq_elabFlat
*Theorem.* A statement without a child block needs to know only which
of its proper parts stay with their variable. For a body of such
statements, consulting the open summary at each step preserves the
explicit statements and the exact order of the live slots. The complete
ordered list of writes is available separately on demand. A body with
a branch or a loop keeps the full account of writes for its inner blocks.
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

:::readable MojoGrimoire.Elab.elabBody MojoGrimoire.Elab.ownedParams MojoGrimoire.Elab.paramEnv MojoGrimoire.Elab.outResult MojoGrimoire.Elab.outResult_nil MojoGrimoire.Elab.skipEntry MojoGrimoire.Elab.skipEntry_drops MojoGrimoire.Elab.elabFun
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
dropped before the body runs, and so is an assigned part of a `var`,
`mut` or `deinit` parameter that the body replaces before any use; the `out` result is kept for the caller,
like a `mut` parameter, so only the value an assignment to it replaces
dies, at its last use (`outResult`), and so is the `self` of an
initializer, which `return e` replaces too. A method that assigns its
`deinit` parameter whole destroys the old value whole, its `__deinit__`
and then its fields, after its last use before the assignment
(`wholeDrops`). On entry the result is empty.
Its drop is skipped even when fields of other parameters die first
(`skipEntry`). Those fields still die in order (`skipEntry_drops`). If the body assigns
the result twice, the second assignment destroys the first value.
The kept slots are live at the end of the body. Each block tracks the references in its own scope. The elements of an `Int` that the
body reads late are marked first (`markBlock`), then its temporaries are named
(`tempBlock`): each hidden variable is a local variable declared where
its temporary is made, so a temporary dies with the values that die
where it does, as the one declared last, or, when it dies at the
call in whose arguments it is made, with that call's temporaries, the
last made first (`Elaborated.opAt`). A `deinit` parameter dies field by
field, as the `self` of a destructor does, and its fields that die at one
operation die in the order it reads them (`readBlock`). A read through
one returned reference orders its origins by path length, then by
field names (`originOrder`). Every body is made explicit
from its summaries of liveness. This gives the body that `elabBlockLive`
gives (`elabBody_live`), including for loops with `break` and `continue`.
:::

:::readable MojoGrimoire.Elab.elabDeinit
*Definition: destructors.* In `__deinit__(deinit self)` the fields of
`self` are slots of their own. Those whose values are dropped are owned on
entry. Fields that die at one operation die in the order it reads them.
For example, in `self.b.r = pick(self.b.r, self.a)`, if both old values
die at the call, the old `self.b.r` dies first. Fields the body never
uses die in declaration order before the body runs. A part inside a
field that the body assigns, `self.a.x`, is a slot below the field's:
its old value dies at its own last use, before the body runs when the
body replaces it before any use; only the parts of `self` can die before
the body runs, as a local variable does not exist yet. The body's
elements of an `Int` read late are marked, and its temporaries named, as
in a function.
:::

:::readable MojoGrimoire.Elab.elabStruct MojoGrimoire.Elab.elabProgram
*Definition: programs.* A program is made explicit function by function:
every function, initializer, method and destructor. The initializers a struct declares before its last (`replacedInits`) are left as written: nothing runs them.
:::

```pins
MojoGrimoire.Elab.elabIfWith 11184834522725651112

MojoGrimoire.Elab.elabLoopWith 2163108210661390566

MojoGrimoire.Elab.elabStmt 16170278818032574263

MojoGrimoire.Elab.flatWrites 9793831678767809875

MojoGrimoire.Elab.flatBlock_eq 9773290289364674969

MojoGrimoire.Elab.elabFlat 16345344164505434919

MojoGrimoire.Elab.elabBlockTree_eq_elabFlat 1202026931851320923

MojoGrimoire.Elab.elabBlockLive 17171864454929963572

MojoGrimoire.Elab.elabBlock 17302016011124808687

MojoGrimoire.Elab.elabBody 14684904994178289816

MojoGrimoire.Elab.ownedParams 5274301220578950193

MojoGrimoire.Elab.paramEnv 3932934514540831441

MojoGrimoire.Elab.outResult 7104727928106073074

MojoGrimoire.Elab.outResult_nil 474485785732775423

MojoGrimoire.Elab.skipEntry 9420252467333591785

MojoGrimoire.Elab.skipEntry_drops 13322695755739525297

MojoGrimoire.Elab.elabFun 7664049720541965734

MojoGrimoire.Elab.elabDeinit 16731260776384528464

MojoGrimoire.Elab.elabStruct 13869503753971393717

MojoGrimoire.Elab.elabProgram 14355933193890104969

MojoGrimoire.Elab.elabStmtLive 14837565259269057359

MojoGrimoire.Elab.elabStmtLive_snd 4941703082564434782

MojoGrimoire.Elab.elabStmtTree 941713745481952565

MojoGrimoire.Elab.elabBlockTree 11186238093063254420
```
