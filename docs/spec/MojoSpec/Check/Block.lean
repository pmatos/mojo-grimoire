import VersoManual
import MojoGrimoire.Check.Block
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Block`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Blocks: readable blocks" =>

:::moduleDocs
:::

The checking of blocks: the statements of a block in order, the conditions
of `if` and loops, and the joins of their branches and iterations. A body
starts from the states its parameters enter in (`paramState`, `bodyStates`),
including the receiver of a method that declares its `self` `out` outside
`__init__`, which has type `None`.

:::readable MojoGrimoire.Check.checkCond MojoGrimoire.Check.checkStmt MojoGrimoire.Check.checkScope MojoGrimoire.Check.checkBlock MojoGrimoire.Check.checkBlock_cons MojoGrimoire.Check.checkBlock_nil MojoGrimoire.Check.checkStmt_expr MojoGrimoire.Check.checkElse MojoGrimoire.Check.checkElseOf
*Rule: blocks.* A statement that holds no block, including a standalone
expression, is checked by the rule of statements. A condition needs a
$`\mathsf{Bool}`. A condition whose type lacks `__bool__` gives
`missingMethod` (`MojoGrimoire.Parse.inferCond`). The test
$`\mathsf{truth}\ c` of an $`\mathsf{Int}` or a list gives `typeMismatch`
in a program that holds a constant test that makes code dead
(`rejectFolded`).

* `if` needs a $`\mathsf{Bool}` condition and joins only branches that can run
  and reach their ends, each a scope of its own; a variable that holds its
  value after one of two such branches only is destroyed at the join
  (`checkJoinEnds`). A `while` needs a $`\mathsf{Bool}` condition and a
  body that keeps what was initialized before the condition, since the
  condition runs again: a part that the condition moves out must be
  assigned again by the body. When the body can reach its end,
  the next iteration starts from the state before the loop with $`M`,
  $`H`, $`T`, $`P` and the invalidated references joined with those the
  body leaves; when that adds anything, the condition and the body are
  checked once more from it. After the loop, which may have run any number
  of times, the state is the one after that second check of the
  condition, with $`M`, $`H`, $`T` and $`P` joined with those of the
  second check of the body when it can reach its end. When nothing was
  added, or the first check of the body cannot reach its end, it is the
  state after the first check of the condition. The edges that
  either check of the body sends to a clause around the loop join.
* Inside a loop's body, a `break` or a `continue` ends the variables of
  the scopes it leaves (`checkLoopExit`), and the point after it cannot
  be reached. The state at the next test joins, as branches join, the
  state at the end of the body with those that the body's `continue`
  statements leave; the state after the loop joins the state above with
  those that the body's `break` statements leave, in either check of the
  body. A literal false test rules out the body. A literal true test
  leaves only reachable breaks as possible exits. A `break` or a
  `continue` of a loop nested in the body belongs to
  that loop alone.

* A case of a `match` is a scope. The cases after it start from what the case
  leaves where it fails, joined, and cannot be reached when it never fails. The
  state after the `match` joins what each case leaves at its end.

A block checks its statements in order, and the changes recorded for
operands start afresh with each statement, and no change that a late
getter makes waits for an operation then (`operation`): its empty case succeeds and
leaves the state, and its head checks after that reset, then its tail. What the instantiation phase records in a
branch or a loop's body is kept after it, in the order of the text.
:::

:::readable MojoGrimoire.Check.outSelfState MojoGrimoire.Check.fieldless MojoGrimoire.Check.initSelfState MojoGrimoire.Check.bodyStates MojoGrimoire.Check.bodyStates_names MojoGrimoire.Check.bodyStates_congr MojoGrimoire.Check.bodyStates_of_no_out
*Definition: the state of an output parameter.* In `__init__`, `out self`
has the declared struct type. When the struct has no fields, the
receiver already holds a whole value. It may be read or replaced
immediately, and a bare `return` needs no prior write. Moving it out
requires a replacement before the initializer returns. When the struct has fields, the receiver starts
with none of them initialized.

In another method, `out self` has type `None`. It holds nothing and is
never built, since `None` has no field and no initializer.

The remaining parameters start in their ordinary states (`paramState`).
An `out` result starts constructing and holds nothing. Each parameter
keeps its name. The entry records depend only on the parameters, the
declaration's name and which struct types have no fields.
:::

:::readable MojoGrimoire.Check.guardedHead MojoGrimoire.Check.leavingBody MojoGrimoire.Check.checkGuarded
*Protected suites.* The body of a `try` with a handler can raise.
An `except` can rethrow to an enclosing handler or a raising caller.
The normal path passes through any `else`. A handler starts from what the error
edges of its body leave, and cannot be reached when none does; an
`else` and a handler send their own errors to the clause around them. The types
in the `else` are examined after those in the handlers.
A `finally` is checked by a rule of its own (`checkFinally`), and a copy of
its cleanup for a way out only when that way is. The handler of a `with` whose
`__exit__` takes errors is there only when an error of the body reaches it.
:::

:::readable MojoGrimoire.Check.prepareRefs
*Rule: origins of a receiver.* Each statement starts with an empty
record of changes to its operands. Each call used as a place has the type,
origins, mutability and temporary storage of its result; a value that
a temporary holds has no origin and may not be changed. These facts
are available throughout the statement. The call's arguments and their
effects are checked where the call occurs. An error edge still pending
leaves first.
A statement that uses the target of a pointer needs every place that the pointer
may point to whole.
:::

:::readable MojoGrimoire.Check.checkCases
*Definition: a case and those after it.* They are checked in the order of the
text, each from the failures of the one before it.
:::

```pins
MojoGrimoire.Check.checkGuarded 9481212287259087764

MojoGrimoire.Check.guardedHead 2088635954109061725

MojoGrimoire.Check.checkCond 7909191457462506766

MojoGrimoire.Check.checkStmt 12420768665198127129

MojoGrimoire.Check.checkScope 166070418964333972

MojoGrimoire.Check.checkBlock 9072998160433479033

MojoGrimoire.Check.checkStmt_expr 2285130373008814901

MojoGrimoire.Check.outSelfState 14626807518115791230

MojoGrimoire.Check.fieldless 11755611782404401086

MojoGrimoire.Check.initSelfState 4114213399203079148

MojoGrimoire.Check.bodyStates 8824997779735708896

MojoGrimoire.Check.bodyStates_names 5662041576603795106

MojoGrimoire.Check.bodyStates_congr 1295366060735704204

MojoGrimoire.Check.bodyStates_of_no_out 11970317655809950363

MojoGrimoire.Check.checkBlock_cons 8927501321062348664

MojoGrimoire.Check.checkBlock_nil 15288416783403398730

MojoGrimoire.Check.prepareRefs 16080641988455574327

MojoGrimoire.Check.leavingBody 16478971751617356140

MojoGrimoire.Check.checkElse 16410378521004227033

MojoGrimoire.Check.checkElseOf 2544194518087127830

MojoGrimoire.Check.checkCases 14067683465522617173
```
