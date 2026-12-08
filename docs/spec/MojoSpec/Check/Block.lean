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

:::moduleDocs (fingerprint := "2561576247532628025")
:::

The checking of blocks: the statements of a block in order, the conditions
of `if` and loops, and the joins of their branches and iterations.

:::readable MojoGrimoire.Check.checkCond MojoGrimoire.Check.checkStmt MojoGrimoire.Check.checkScope MojoGrimoire.Check.checkBlock MojoGrimoire.Check.checkStmt_expr (fingerprint := "12912420845031534637")
*Rule: blocks.* A statement that holds no block, including a standalone
expression, is checked by the rule of statements. A condition needs a $`\mathsf{Bool}`: inference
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
