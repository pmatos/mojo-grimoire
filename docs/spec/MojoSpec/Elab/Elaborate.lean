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

A statement of a protected body that may raise keeps the values its handler or
cleanup can still read. When it does not raise, a value kept only for its error
dies right after it (`withEdges`). When it raises, a value that was last used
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

Numbers, texts, functions and lists are dropped at these points as values of
struct type are, though only a struct can print as it is destroyed.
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
expressions, `MojoGrimoire.Elab.Assign` assignments and
`MojoGrimoire.Elab.Statements` statements and blocks; this module makes
explicit whole bodies.

:::readable MojoGrimoire.Elab.writtenParams
*Definition: the order of the parameters.* A call converts the arguments for `*xs` before all others, so a
function with a number of arguments for it has these parameters first. Parameters that die
at once die in the order of the text, the last one first: `f(1, 2, 3)` for
`def f(var a: T, var *xs: T)` destroys 3, 2 and then 1.
:::

:::readable MojoGrimoire.Elab.elabBody MojoGrimoire.Elab.ownedParams MojoGrimoire.Elab.paramEnv MojoGrimoire.Elab.outResult MojoGrimoire.Elab.outResult_nil MojoGrimoire.Elab.resultSlot MojoGrimoire.Elab.skipEntry MojoGrimoire.Elab.skipEntry_drops MojoGrimoire.Elab.elabFun (pin := MojoGrimoire.Elab.wholeDrops) (pin := MojoGrimoire.Elab.oldWholeDrop) (pin := MojoGrimoire.Elab.originOrder) (pin := MojoGrimoire.Elab.compareOrigins)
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
initializer, which `return e` replaces too. On entry the `out` result is empty.
Its drop is skipped even when fields of other parameters die first
(`skipEntry`). Those fields still die in order (`skipEntry_drops`). If the body assigns
the result twice, the second assignment destroys the first value.

While a cleanup runs, a pending `return` has a slot of its own if the
result requires destruction and is neither a reference nor an `out`
result (`resultSlot`). This slot precedes the other owned slots.

If a method assigns a `deinit` parameter whole at the top level of its
body, the old value dies whole, its `__deinit__` and then its fields
(`wholeDrops`). It dies after the last statement before the first such
assignment that uses one of its fields, or before the body runs if none
does (`oldWholeDrop`).

The kept slots are live at the end of the body. Each block tracks
the references in its own scope. A call in a leading loop sees
the bindings on entry to the body, including any references captured
by a closure. The elements of an `Int` that the
body reads late are marked first (`markBlock`), then its temporaries are named
(`namedTemps`): each hidden variable is a local variable declared where
its temporary is made, so a temporary dies with the values that die
where it does, as the one declared last, or, when it dies at the
call in whose arguments it is made, with that call's temporaries, the
last made first (`Elaborated.opAt`). A `deinit` parameter dies field by
field, as the `self` of a destructor does, and its fields that die at one
operation die in the order it reads them (`readBlock`). A read through
one returned reference reads its origins together (`originOrder`).
Among origins of one parameter, the last step decides. The parameter
itself comes first, then a list element, then a field. For steps of the
same kind, compare their starting places in the same way, then the field
names (`compareOrigins`). Every body is made explicit
from its summaries of liveness. This gives the body that `elabBlockLive`
gives (`elabBody_live`), including for loops with `break` and `continue`.
:::

:::readable MojoGrimoire.Elab.BlockPlan.body MojoGrimoire.Elab.BlockPlan.body_eq MojoGrimoire.Elab.elabBodyIndexed MojoGrimoire.Elab.elabBody_eq_indexed
The scope on entry to the body includes the result slot's type.
Each loop body starts with the bindings in scope at the loop,
even when the first statement of that body is another loop.

*Theorem.* Selecting owned occurrences by position and carrying
the live slots in layers gives the same explicit body, including
the drops of parameters before the first statement. No assumption
of distinct slots or of distinct declarations is needed.
:::

```pins
MojoGrimoire.Elab.BlockPlan.body 7083089999931990615

MojoGrimoire.Elab.BlockPlan.body_eq 16206305027186317756

MojoGrimoire.Elab.elabBodyIndexed 13367049439387139014

MojoGrimoire.Elab.elabBody_eq_indexed 5346398881722860428

MojoGrimoire.Elab.elabBody 10633417022969481817

MojoGrimoire.Elab.ownedParams 17813571617926097473

MojoGrimoire.Elab.paramEnv 3706944385301848458

MojoGrimoire.Elab.outResult 13639155480744781698

MojoGrimoire.Elab.outResult_nil 474485785732775423

MojoGrimoire.Elab.skipEntry 10674952496235926474

MojoGrimoire.Elab.skipEntry_drops 13322695755739525297

MojoGrimoire.Elab.elabFun 14463560491156152053

MojoGrimoire.Elab.resultSlot 10289592127695868891

MojoGrimoire.Elab.writtenParams 15955507081962197717

MojoGrimoire.Elab.wholeDrops 7204127114999024449

MojoGrimoire.Elab.oldWholeDrop 10034949185531355455

MojoGrimoire.Elab.originOrder 8717075488521001256

MojoGrimoire.Elab.compareOrigins 5867852323296343768
```
