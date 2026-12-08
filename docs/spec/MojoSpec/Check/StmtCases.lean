import VersoManual
import MojoGrimoire.Check.StmtCases
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What validation does with a statement, case by case" =>

:::moduleDocs (fingerprint := "13606215454689779085")
:::

The facts below state what validation does with one statement, one case at
a time.

:::readable MojoGrimoire.Check.rejectBinarySelf_var (fingerprint := "13606215454689779085")
*Fact: a variable on both sides of an operator.* An assignment to a
variable $`x` whose value reads $`x` as the left operand of a binary
operator is not rejected for that reason: the place $`x` has plain
indices, so no index of it is evaluated twice, and the value is checked as
usual.
:::
