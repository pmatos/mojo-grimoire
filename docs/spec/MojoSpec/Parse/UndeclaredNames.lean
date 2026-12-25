import VersoManual
import MojoGrimoire.Parse.UndeclaredNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Names that nothing declares: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.undeclared MojoGrimoire.Parse.Expr.hasUndeclared MojoGrimoire.Parse.Place.hasUndeclared MojoGrimoire.Parse.Expr.listUndeclared
*Definition: undeclared names.* A name is undeclared when no variable in scope has it, and no
declaration of the program, of what it imports or of the prelude does. An expression with such a
name has no type, and the name is its error, `unknownVariable`. So a loop over it is an error too, and
not outside the subset.
:::

```pins

MojoGrimoire.Parse.TyEnv.undeclared 13904635122856606984

MojoGrimoire.Parse.Expr.hasUndeclared 1138782375473427197

MojoGrimoire.Parse.Place.hasUndeclared 11967809693560359402

MojoGrimoire.Parse.Expr.listUndeclared 6538446878018395664
```
