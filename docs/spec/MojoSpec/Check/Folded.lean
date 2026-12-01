import VersoManual
import MojoGrimoire.Check.Folded
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Folded`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Constant tests: readable blocks" =>

:::moduleDocs (fingerprint := "5716816021222732173")
:::

:::readable MojoGrimoire.Check.Folding MojoGrimoire.Check.comparison MojoGrimoire.Check.Folding.binary (fingerprint := "4946572739523448199")
*Definition: constant tests.* A walk of an expression finds its value
when it is an integer literal expression, its truth value when it is a
constant test, and whether it holds code that a constant test makes
dead. Arithmetic on integer literals has a value, $`\mathsf{true}` as a
test when it is not zero. A comparison of two integer literal
expressions, or of two constant tests with $`\mathsf{False}` first, is
a constant test. An $`\mathsf{and}` or an $`\mathsf{or}` is one when
its left operand decides it, or when both operands are constant; when
the left operand decides it and the right operand is no constant test,
the right operand is dead code.
:::

:::readable MojoGrimoire.Check.Expr.folding MojoGrimoire.Check.Expr.listFolds MojoGrimoire.Check.Place.folds MojoGrimoire.Check.condFolds MojoGrimoire.Check.Stmt.folds MojoGrimoire.Check.blockFolds (fingerprint := "10281828578053758584")
*Definition: code made dead.* One walk of an expression folds it: a
$`\mathsf{Bool}` literal, an integer literal expression, and
$`\mathsf{not}`, $`\mathsf{truth}`, $`\mathsf{and}`, $`\mathsf{or}`
and comparisons of constant tests are constant tests, and dead code in
any operand, argument, element or index is dead code in the expression.
The model takes a few more shapes as constant than the compiler folds,
such as `1 and 2`, which only keeps more programs rejected. A statement
holds dead code when an expression in it does, or when it is an `if` or
a loop whose condition is a constant test, which makes a branch, the
body, or what follows an endless loop dead. A block does when one of its
statements does.
:::

:::readable MojoGrimoire.Check.programFolds MojoGrimoire.Check.rejectFolded (fingerprint := "531119639409999714")
*Rule: tests in a program that folds.* Code that the compiler makes dead
is no use of the values it names, which then die earlier than the model
destroys them; #346 holds this for Modular's answer. Before #187 the
checker rejected every test of an $`\mathsf{Int}` or a list as
`typeMismatch`, and in a program that holds a constant test that makes
code dead in any body (`programFolds`) it still does: the test of
$`\mathsf{not}`, of a condition, and of $`\mathsf{and}` and
$`\mathsf{or}` once their operands are checked. The checker walks the
program when a body's check first meets such a test, and keeps the
answer in its state for the rest of that body. A program without a constant test runs such tests as the
compiler does (#187).
:::
