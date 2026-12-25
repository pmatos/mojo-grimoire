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
them reported, whether it is reached or not. A function also reaches what the
default values of its parameters call, even if every call gives those
parameters.
:::

```pins
MojoGrimoire.Check.Reached 9887727669686310161

MojoGrimoire.Check.Ty.reaches 1953992010616786953

MojoGrimoire.Check.Expr.reaches 3411209745846359974

MojoGrimoire.Check.Expr.listReaches 7655769533128444055

MojoGrimoire.Check.Place.reaches 323339299174722534

MojoGrimoire.Check.Stmt.reaches 8403547374932727749

MojoGrimoire.Check.Stmt.listReaches 17103444738880066891

MojoGrimoire.Check.FunDecl.reaches 3790672153155878580

MojoGrimoire.Check.Reached.bodies 9584074119906532394

MojoGrimoire.Check.reachedFrom 16370733967372260445

MojoGrimoire.Check.flowPart 1207014432870367072
```
