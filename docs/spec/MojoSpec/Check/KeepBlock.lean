import VersoManual
import MojoGrimoire.Check.KeepBlock
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Plain blocks keep a variable" =>

:::moduleDocs (fingerprint := "6093420324472749262")
:::

In a function with no origin, a statement of plain operands keeps the
record of every variable it does not write: it may add variables before
the others, but none of that name, and it keeps the names of the others. A scope keeps the record and the
names of all the variables, since it removes the variables it adds.

:::readable MojoGrimoire.Check.Untouched.plainStmt MojoGrimoire.Check.Untouched.plainBlock MojoGrimoire.Check.Untouched.returnsSelf MojoGrimoire.Check.Untouched.stmtWrites MojoGrimoire.Check.Untouched.blockWrites (fingerprint := "14900226866121805460")
The plain statements are `pass`, an expression statement, a `print` and a
`return` of plain operands, a declaration with a plain initializer, an
assignment of a plain value to a variable, and an `if` and a `while` loop
of a plain test and plain blocks. Checking a plain statement may change
the record of the variable it declares or assigns, the one a `return`
moves out, `self` when a `return` assigns it, and those of its blocks.
:::

:::readable MojoGrimoire.Check.Untouched.stmt_decl_settles MojoGrimoire.Check.Untouched.checkStmt_settles MojoGrimoire.Check.Untouched.checkBlock_settles MojoGrimoire.Check.Untouched.checkScope_plain (fingerprint := "15544305901353610477")
In a function with no origin, a plain statement or block settles each
variable it does not write, and a plain scope keeps it and the names of
all the variables.
:::
