import VersoManual
import MojoGrimoire.Check.ReachedBodies
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Bodies that a program reaches" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.Reached MojoGrimoire.Check.Ty.reaches MojoGrimoire.Check.Expr.reaches MojoGrimoire.Check.Expr.listReaches MojoGrimoire.Check.Place.reaches MojoGrimoire.Check.Stmt.reaches MojoGrimoire.Check.Stmt.listReaches MojoGrimoire.Check.FunDecl.reaches
*Definition: what a body reaches.* A body reaches the functions and the
initializers that it calls, the methods of each name that it calls, and the
structs whose values it holds. An operand or a branch that a constant test
rules out reaches nothing. A call after a `return` counts, and so does one in
a loop that never starts. So does a call in a branch that a `comptime if` does
not choose.
:::

:::readable MojoGrimoire.Check.Reached.bodies MojoGrimoire.Check.reachedFrom
A function that is reached leads on to what its own body reaches. A value of a
struct leads to its destructor, to how it is copied and moved, to its fields,
and to the methods that its traits require. It leads to any other method once
something that is reached calls a method of that name.
:::

:::readable MojoGrimoire.Check.flowPart
*Rule: errors of paths in other files.* A variable that is used without a
value and a missing `return` are errors in every body of the main file. In
another file they are errors only in a body that the main file reaches. All
other errors do not depend on this: a declaration that the program needs has
them reported, whether it is reached or not.
:::

```pins

MojoGrimoire.Check.Reached 9887727669686310161

MojoGrimoire.Check.Ty.reaches 16833708855740579351

MojoGrimoire.Check.Expr.reaches 13053104727242067748

MojoGrimoire.Check.Expr.listReaches 1334880478870080350

MojoGrimoire.Check.Place.reaches 11906291056472402739

MojoGrimoire.Check.Stmt.reaches 8326253933389646141

MojoGrimoire.Check.Stmt.listReaches 6579867025900145787

MojoGrimoire.Check.FunDecl.reaches 8348246869586777524

MojoGrimoire.Check.Reached.bodies 8262608217714032639

MojoGrimoire.Check.reachedFrom 2843848249046945054

MojoGrimoire.Check.flowPart 16665874659617784429
```
