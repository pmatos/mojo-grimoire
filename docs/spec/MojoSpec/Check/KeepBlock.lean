import VersoManual
import MojoGrimoire.Check.KeepBlock
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Plain blocks keep a variable" =>

:::moduleDocs
:::

In a function with no origin, a statement of plain operands keeps the
record of every variable it does not write: it may add variables before
the others, but none of that name, and it keeps the names of the others. A scope keeps the record and the
names of all the variables, since it removes the variables it adds.

:::readable MojoGrimoire.Check.Untouched.plainStmt MojoGrimoire.Check.Untouched.plainBlock MojoGrimoire.Check.Untouched.returnsSelf MojoGrimoire.Check.Untouched.stmtWrites MojoGrimoire.Check.Untouched.blockWrites
The plain statements are `pass`, an expression statement, a `print` and a
`return` of plain operands, a declaration with a plain initializer, an
assignment of a plain value to a variable, and an `if` and a `while` loop
of a plain test and plain blocks. Checking a plain statement may change
the record of the variable it declares or assigns, the one a `return`
moves out, `self` when a `return` assigns it, and those of its blocks.
:::

:::readable MojoGrimoire.Check.Untouched.plainStmt_ownExits MojoGrimoire.Check.Untouched.plainBlock_ownExits
A plain statement or block holds no $`\mathsf{break}` or
$`\mathsf{continue}`.
:::

:::readable MojoGrimoire.Check.Untouched.stmt_decl_settles MojoGrimoire.Check.Untouched.checkStmt_settles MojoGrimoire.Check.Untouched.checkBlock_settles MojoGrimoire.Check.Untouched.checkScope_plain
In a function with no origin, a plain statement or block settles each
variable it does not write, and a plain scope keeps it and the names of
all the variables. In a declaration, validating the plain initializer preserves all existing records before any new one is introduced.
:::

```pins
MojoGrimoire.Check.Untouched.plainStmt 13437577702050890740

MojoGrimoire.Check.Untouched.plainBlock 13159459111661997788

MojoGrimoire.Check.Untouched.returnsSelf 7144818242390160676

MojoGrimoire.Check.Untouched.stmtWrites 15727567152640103320

MojoGrimoire.Check.Untouched.blockWrites 10365050735936131363

MojoGrimoire.Check.Untouched.stmt_decl_settles 7202123638057939006

MojoGrimoire.Check.Untouched.checkStmt_settles 7578058105795575718

MojoGrimoire.Check.Untouched.checkBlock_settles 300084273402404117

MojoGrimoire.Check.Untouched.checkScope_plain 2081704379297089379

MojoGrimoire.Check.Untouched.plainStmt_ownExits 14463323417168311625

MojoGrimoire.Check.Untouched.plainBlock_ownExits 4415323504242335091
```
