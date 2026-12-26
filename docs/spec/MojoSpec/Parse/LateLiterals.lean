import VersoManual
import MojoGrimoire.Parse.LateLiterals
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Literals passed as views" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.placeVars MojoGrimoire.Parse.exprVars MojoGrimoire.Parse.listVars
*Definition: the variables of an expression.* These are all the variables
that its text names, those in the indices of its places included.
:::

:::readable MojoGrimoire.Parse.viewedLiteral? MojoGrimoire.Parse.listsViewed MojoGrimoire.Parse.TyEnv.lateLiterals MojoGrimoire.Parse.TyEnv.givenLate
*Rule: a literal passed as a view.* In `f([x], g(x))`, where $`f` takes a view, the
elements of the literal are evaluated in their turn, but the places among them
are read, and the list is made, once every argument is evaluated. So the view
shows the $`x` that $`g` leaves, as a list passed to a `List` parameter holds it,
and the list dies as any temporary of the call does. When $`g` moves $`x` away, the
literal uses a value that is gone, `uninitializedUse`. An operator or a call among
the elements gives its value in its turn.

The kind of call makes no difference: a function, a method, an initializer or a
function value. A view that the program writes, as in `f(Span([x]), g(x))` or
`f([x][:], g(x))`, is a call, which makes the list in its turn.
:::

```pins

MojoGrimoire.Parse.placeVars 8602340266142431926

MojoGrimoire.Parse.exprVars 9877196425160067243

MojoGrimoire.Parse.listVars 6010837703125531062

MojoGrimoire.Parse.viewedLiteral? 2601771213538010732

MojoGrimoire.Parse.listsViewed 20876889289559276

MojoGrimoire.Parse.TyEnv.lateLiterals 15988173805046391053

MojoGrimoire.Parse.TyEnv.givenLate 9209501486139033575
```
