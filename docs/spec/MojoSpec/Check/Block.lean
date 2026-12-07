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

:::moduleDocs (fingerprint := "15733050868540048467")
:::

The checking of blocks: the statements of a block in order, the conditions
of `if` and loops, and the joins of their branches and iterations. A body
starts from the states its parameters enter in (`paramState`, `bodyStates`),
including the receiver of a method that declares its `self` `out` outside
`__init__`, which has type `None`.

:::readable MojoGrimoire.Check.checkCond MojoGrimoire.Check.checkStmt MojoGrimoire.Check.checkScope MojoGrimoire.Check.checkBlock (fingerprint := "8518700597615512863")
*Rule: blocks.* A statement that holds no block is checked by the rule
of statements, and a condition needs a $`\mathsf{Bool}`: inference
makes one of an $`\mathsf{Int}` or a list its test $`\mathsf{truth}\ c`
(`MojoGrimoire.Parse.inferCond`). That test is `typeMismatch` in a
program that holds a constant test that makes code dead
(`rejectFolded`).

* `if` needs a $`\mathsf{Bool}` condition and joins its branches, each a
  scope of its own; `while` needs a $`\mathsf{Bool}` condition and a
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

A block checks its statements in order, and the changes recorded for
operands start afresh with each statement. What the instantiation phase records in a
branch or a loop's body is kept after it, in the order of the text.
:::

:::readable MojoGrimoire.Check.paramState (fingerprint := "17933977108324489146")
*Definition: parameters on entry.* A `read` parameter is read-only, a
`ref` parameter held as one, read-only too but subscripted as one that
may change, a `mut` parameter mutable, a `var` parameter owned, the
`self` of `__init__` constructing and wholly uninitialized, and the
`self` of `__deinit__` dying. No parameter starts with a field moved out,
touched or built from its fields, and each holds its whole value but the
`self` of `__init__`, which holds nothing.
:::

:::readable MojoGrimoire.Check.outSelfState MojoGrimoire.Check.bodyStates MojoGrimoire.Check.bodyStates_names MojoGrimoire.Check.bodyStates_congr MojoGrimoire.Check.bodyStates_of_no_out (fingerprint := "4391969227159470338")
*Definition: an `out` method's receiver.* A method other than
`__init__` that declares its `self` `out` has, in its body, a `self` of
type $`\mathsf{None}`: it starts constructing, holds nothing, and is never
built, since $`\mathsf{None}` has no field and no initializer. A body
starts from its parameters' states ($`\mathtt{paramState}`), with this
`self` the exception; where no parameter is `out`, those are the states
that $`\mathtt{paramState}` gives. Each state carries its parameter's
name, and the states depend only on the parameters and the declaration's
name.
:::
