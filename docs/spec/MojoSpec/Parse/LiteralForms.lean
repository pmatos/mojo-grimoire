import VersoManual
import MojoGrimoire.Parse.LiteralForms
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The form of a literal" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.literalForm MojoGrimoire.Parse.TyEnv.openLiteral
*Definition: the form of a literal.* A literal written with no type takes the
type of the list or array expected there, and one written with a type keeps
that. A type of the library, of tuples, of optional values or of variants makes
its value from the elements, and names of functions make a literal of
functions where nothing gives it a type. Any other literal is a sequence of its
elements, which are expected to have its element type, and which with no such
type merge to one (`literalResult`).
:::

```pins

MojoGrimoire.Parse.TyEnv.literalForm 8175915329845016689

MojoGrimoire.Parse.TyEnv.openLiteral 8507296884563933862
```
