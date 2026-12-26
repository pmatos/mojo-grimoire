import VersoManual
import MojoGrimoire.Parse.ViewOperators
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Comparing views" =>

:::moduleDocs
:::

The operators `==` and `!=` with a view on either side call the methods of
the view.

:::readable MojoGrimoire.Parse.TyEnv.viewCompared MojoGrimoire.Parse.TyEnv.viewComparison
*Definition: the comparison of a view.* The other operand may be a view, a
list, an array or a list literal. A list or an array that a place holds is
taken as the view of all of its elements. A literal takes the type of a list
with the elements of the view. With the literal on the left, the
comparison is that of the view with the literal.
:::

:::readable MojoGrimoire.Parse.TyEnv.listComparison
*Definition: comparing two lists of views of a text or of pointers.* They are compared by the methods
`__eq__` and `__ne__` of the left one, and two arrays of pointers also by those of the order, such as `__lt__`. A
list literal takes the type of the other side.
:::

```pins
MojoGrimoire.Parse.TyEnv.viewCompared 7335370607193779833

MojoGrimoire.Parse.TyEnv.viewComparison 2190945409913274652

MojoGrimoire.Parse.TyEnv.listComparison 8738689910711025866
```
