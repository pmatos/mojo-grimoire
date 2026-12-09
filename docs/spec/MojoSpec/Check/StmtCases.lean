import VersoManual
import MojoGrimoire.Check.StmtCases
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What validation does with a statement, case by case" =>

:::moduleDocs (fingerprint := "12715724854984796582")
:::

The facts below state what validation does with one statement, one case at
a time.

:::readable MojoGrimoire.Check.rejectBinarySelf_var MojoGrimoire.Check.checkReturnValue_other MojoGrimoire.Check.rejectSubscriptTarget_var MojoGrimoire.Check.checkAssign_eq (fingerprint := "10283218321426828882")
*Fact: a variable on both sides of an operator.* An assignment to a
variable $`x` whose value reads $`x` as the left operand of a binary
operator is not rejected for that reason: the place $`x` has plain
indices, so no index of it is evaluated twice, and the value is checked as
usual.

*Fact: the value of a `return`.* A returned value that is not a variable is
checked as any other expression.

*Fact: an assignment to a variable.* A variable target is no subscript of
a prelude name, so rejecting one passes it and checks the assignment as
the facts above state.

*Fact: the steps of an assignment.* An assignment checks its place and its
value as the facts above state, and gives the place the value when they
hold.
:::
