import VersoManual
import MojoGrimoire.Parse.CallShapes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The calls of a program: readable blocks" =>

:::moduleDocs
:::

Which numbers and names of arguments the calls of a program give.

:::readable MojoGrimoire.Parse.calledName MojoGrimoire.Parse.CallShape MojoGrimoire.Parse.shapeOf MojoGrimoire.Parse.valueName
*Definition: the shape of a call.* It has the name that the call is written with, the
number of the arguments given by position, and the names of the others in the order of
the text.
:::

:::readable MojoGrimoire.Parse.Place.callShapes MojoGrimoire.Parse.Expr.callShapes MojoGrimoire.Parse.Expr.listCallShapes MojoGrimoire.Parse.Stmt.callShapes MojoGrimoire.Parse.Stmt.blockCallShapes MojoGrimoire.Parse.programCalls MojoGrimoire.Parse.programCallSizes
*Definition: the calls of a program.* They are those in the bodies of all its declarations.
A subscript is a call of `__getitem__` and of `__setitem__`, and a call of the value of a
variable one of `__call__`. Where a value may convert to a struct by an initializer declared `@implicit`, that is a call of
the initializer with one argument.
:::

```pins
MojoGrimoire.Parse.calledName 8836022164801661726

MojoGrimoire.Parse.CallShape 2711787046741721991

MojoGrimoire.Parse.shapeOf 8553704410570352588

MojoGrimoire.Parse.valueName 15718218737395964160

MojoGrimoire.Parse.Place.callShapes 13132427024761361149

MojoGrimoire.Parse.Expr.callShapes 12340387027019031415

MojoGrimoire.Parse.Expr.listCallShapes 13325526659866073422

MojoGrimoire.Parse.Stmt.callShapes 8526989252922506583

MojoGrimoire.Parse.Stmt.blockCallShapes 70136811740910333

MojoGrimoire.Parse.programCalls 6394451788492055409

MojoGrimoire.Parse.programCallSizes 9062163925663381341
```
