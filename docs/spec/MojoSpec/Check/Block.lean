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

:::readable MojoGrimoire.Check.checkCond MojoGrimoire.Check.checkStmt MojoGrimoire.Check.checkScope MojoGrimoire.Check.checkBlock MojoGrimoire.Check.checkBlock_cons MojoGrimoire.Check.checkBlock_nil MojoGrimoire.Check.checkStmt_expr
*Rule: blocks.* A statement that holds no block, including a standalone
expression, is checked by the rule of statements. A condition needs a $`\mathsf{Bool}`: inference
makes one of an $`\mathsf{Int}` or a list its test $`\mathsf{truth}\ c`
(`MojoGrimoire.Parse.inferCond`). That test is `typeMismatch` in a
program that holds a constant test that makes code dead
(`rejectFolded`).

* `if` needs a $`\mathsf{Bool}` condition and joins only branches that can run
  and reach their ends, each a scope of its own. A `while` needs a $`\mathsf{Bool}` condition and a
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
  state after the first check of the condition.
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

A block checks its statements in order, and the changes recorded for
operands start afresh with each statement: its empty case succeeds and
leaves the state, and its head checks after that reset, then its tail. What the instantiation phase records in a
branch or a loop's body is kept after it, in the order of the text.
:::

:::readable MojoGrimoire.Check.outSelfState MojoGrimoire.Check.bodyStates MojoGrimoire.Check.bodyStates_names MojoGrimoire.Check.bodyStates_congr MojoGrimoire.Check.bodyStates_of_no_out
*Definition: an `out` method's receiver.* A method other than
`__init__` that declares its `self` `out` has, in its body, a `self` of
type $`\mathsf{None}`: it starts constructing, holds nothing, and is never
built, since $`\mathsf{None}` has no field and no initializer. A body
starts from its parameters' states ($`\mathtt{paramState}`), with this
`self` the exception: another `out` parameter, a function's or a method's
result, starts as $`\mathtt{paramState}` gives it, constructing and
holding nothing. Where no parameter is `out`, those are the states
that $`\mathtt{paramState}` gives. Each state carries its parameter's
name, and the states depend only on the parameters and the declaration's
name.
:::

```pins
MojoGrimoire.Check.checkCond 560925219209091127

MojoGrimoire.Check.checkStmt 7934708728109941746

MojoGrimoire.Check.checkScope 12124084810783980656

MojoGrimoire.Check.checkBlock 14618436639663816719

MojoGrimoire.Check.checkStmt_expr 2285130373008814901

MojoGrimoire.Check.outSelfState 14456890537342041849

MojoGrimoire.Check.bodyStates 16696241287014284290

MojoGrimoire.Check.bodyStates_names 822697932521232851

MojoGrimoire.Check.bodyStates_congr 2423622948174088307

MojoGrimoire.Check.bodyStates_of_no_out 17804726308065467341

MojoGrimoire.Check.checkBlock_cons 6121203061211706275

MojoGrimoire.Check.checkBlock_nil 15288416783403398730
```
