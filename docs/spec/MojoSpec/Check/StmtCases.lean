import VersoManual
import MojoGrimoire.Check.StmtCases
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What validation does with a statement, case by case" =>

:::moduleDocs (fingerprint := "7799240663682076993")
:::

The facts below state what validation does with one statement, one case at
a time.

:::readable MojoGrimoire.Check.rejectBinarySelf_var MojoGrimoire.Check.checkReturnValue_other MojoGrimoire.Check.checkAssign_eq (fingerprint := "898840446887779889")
*Fact: a variable on both sides of an operator.* An assignment to a
variable $`x` whose value reads $`x` as the left operand of a binary
operator is not rejected for that reason: the place $`x` has plain
indices, so no index of it is evaluated twice, and the value is checked as
usual.

*Fact: the value of a `return`.* A returned value that is not a variable is
checked as any other expression.

*Fact: the steps of an assignment.* An assignment checks its place and its
value as the facts above state, and gives the place the value when they
hold.
:::
