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

:::moduleDocs (fingerprint := "4679678242913781168")
:::

Constant tests, and the code they make dead. Mojo folds a
test whose value it knows from literals alone, such as `True`, `1`,
`not 0` or `1 < 2`, and code that the test makes dead is no use of the
values it names: such a value dies right after its last use elsewhere,
earlier than this specification destroys it, also for `Bool` tests.
Whether such code is meant to be checked at all awaits a ruling, which
Appendix A lists. A program that holds a constant test that makes code dead
(`programFolds`) and that validation otherwise accepts is now rejected as
`typeMismatch` at its first such test, by a check of its bodies that
rejects it (`rejectFolded`, `MojoGrimoire.Check.checkProgram`), so that
no program runs with an order of destruction that Mojo does not have. A
program that validation rejects otherwise gets its own first error, as
in Mojo. So does a program that holds an integer
literal expression whose value Mojo, computing at full
precision, and execution, wrapping to 64 bits, find different:
there a constant test could fold otherwise than it runs.

:::readable MojoGrimoire.Check.Folding MojoGrimoire.Check.Folding.differs MojoGrimoire.Check.Folding.used MojoGrimoire.Check.comparison MojoGrimoire.Check.Folding.binary (fingerprint := "15935379981714643099")
*Definition: constant tests.* A walk of an expression finds its value
when it is an integer literal expression, both as Mojo computes
it, at full precision, and as execution does, wrapping each step
to 64 bits; its truth value when it is a constant test; and whether it
holds code that a constant test makes dead. An integer literal
expression whose two values differ, or whose value does not fit in 64
bits, is computed differently, and counts as such code once it is
used whole, not as an operand of arithmetic on literals. Arithmetic on integer literals has a value, $`\mathsf{true}` as a
test when it is not zero. A comparison of two integer literal
expressions, or of two constant tests with $`\mathsf{False}` first, is
a constant test. An $`\mathsf{and}` or an $`\mathsf{or}` is one when
its left operand decides it, or when both operands are constant; when
the left operand decides it and the right operand is no constant test,
the right operand is dead code.
:::

:::readable MojoGrimoire.Check.Expr.folding MojoGrimoire.Check.Expr.listFolds MojoGrimoire.Check.Place.folds MojoGrimoire.Check.condFolds MojoGrimoire.Check.Stmt.folds MojoGrimoire.Check.blockFolds (fingerprint := "15513584185713655106")
*Definition: code made dead.* One walk of an expression folds it: a
$`\mathsf{Bool}` literal, an integer literal expression, and
$`\mathsf{not}`, $`\mathsf{truth}`, $`\mathsf{and}`, $`\mathsf{or}`
and comparisons of constant tests are constant tests, and dead code in
any operand, argument, element or index is dead code in the expression.
The model takes a few more shapes as constant than Mojo folds,
such as `1 and 2`, which only keeps more programs rejected. A temporary fill or an expression cleanup keeps the full folding information of its value. An integer
literal expression computed differently counts as dead code. A statement
holds dead code when an expression in it does, or when it is an `if` or
a loop whose condition is a constant test, which makes a branch, the
body, or what follows an endless loop dead. A block does when one of its
statements does.
:::

:::readable MojoGrimoire.Check.programFolds MojoGrimoire.Check.rejectFolded (fingerprint := "2385494881933714025")
*Rule: tests in a program that folds.* Code that Mojo makes dead
is no use of the values it names, which then die earlier than this
specification destroys them. A program that holds a constant test that makes code dead in any body, or
an integer literal expression computed differently (`programFolds`), and that validation otherwise accepts is rejected as
`typeMismatch`: a last check of its bodies (`checkFolded`) rejects
the test of $`\mathsf{not}`, of a condition, and of $`\mathsf{and}`
and $`\mathsf{or}` once their operands are checked
(`rejectFolded`, `State.folds`). A program without a constant test runs
such tests as Mojo does.
:::
