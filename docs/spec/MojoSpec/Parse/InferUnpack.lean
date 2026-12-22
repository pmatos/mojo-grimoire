import VersoManual
import MojoGrimoire.Parse.InferUnpack
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The types of unpacking" =>

:::moduleDocs
:::

What a pattern means depends on the type of its value and on whether the
value is a place.

:::readable MojoGrimoire.Parse.Place.names MojoGrimoire.Parse.Expr.names MojoGrimoire.Parse.Expr.listNames MojoGrimoire.Parse.Stmt.names MojoGrimoire.Parse.Stmt.blockNames
*Definition: naming a variable.* A statement names a variable when the
variable occurs anywhere in it, as the root of a place, as what is called or
as what is declared.
:::

:::readable MojoGrimoire.Parse.readsPlace MojoGrimoire.Parse.placesOnly MojoGrimoire.Parse.placeOrPlaces
*Definition: a value read as a place.* A place is read where it is, except a
subscript of a struct that has a getter by value and no setter, which makes
a value. A tuple literal holds only places when each of its elements is a
place, or such a literal.
:::

:::readable MojoGrimoire.Parse.takenPart MojoGrimoire.Parse.holdTuple
*Rule: how the parts are taken.* A value, such as the result of a call, a
transfer `t^` or a literal with some element that is a value, becomes a
tuple of its own, and each element moves out of it. A place is held by
reference, and each element is copied out of it. A literal of places alone is
built first, and then its elements are copied out of it as out of a place, so
`var a, b = (x, y)` copies `x` and `y` twice each. An inner pattern takes its
element the way the pattern around it takes its own.
:::

:::readable MojoGrimoire.Parse.unpackStmt MojoGrimoire.Parse.inferUnpack
*Rule: a part that no name keeps.* An element that `_` takes, or a variable
that the program never names again, stays in a tuple whose elements move out.
What stays there dies with the tuple, after the other elements have moved.
:::

:::readable MojoGrimoire.Parse.targetTy MojoGrimoire.Parse.keptName MojoGrimoire.Parse.keptTarget MojoGrimoire.Parse.keptTargets
*Rule: assigning to places.* `a, b = e` expects $`e` to have the type of the
tuple of its places. The indices of the places are evaluated first, in the
order of the text, and a place inside an element of a list or an array, or
in the result of a call, is found then too. The value $`e` comes next, and
the stores last, from left to right. So `a, b = b, a` swaps two variables.
:::

:::readable MojoGrimoire.Parse.starred MojoGrimoire.Parse.unpackError MojoGrimoire.Parse.loopMisfit
*Rule: a pattern that does not fit.* With `var` or in a `for`, a tuple with
another number of elements than the pattern has names gives the names no
type, `invalidType`. A value that is no tuple is a `typeMismatch`, and so is
a tuple of another number of elements assigned to places. No element is
bound to the part `*b`.
:::

:::readable MojoGrimoire.Parse.TyEnv.loopTuple
*Rule: a pattern in a loop.* In `for a, b in xs`, each name is a reference to
a part of the element that the round visits, and cannot change it.
`for var a, b in xs` copies the parts of a borrowed element into variables,
and moves them out of an element that the loop owns.
:::

```pins

MojoGrimoire.Parse.Place.names 13951211454455592525

MojoGrimoire.Parse.Expr.names 18422196150343459881

MojoGrimoire.Parse.Expr.listNames 8000492915076404846

MojoGrimoire.Parse.Stmt.names 12769492306696566053

MojoGrimoire.Parse.Stmt.blockNames 1454310724709650762

MojoGrimoire.Parse.readsPlace 18187822268572805636

MojoGrimoire.Parse.placesOnly 18310350195441208066

MojoGrimoire.Parse.placeOrPlaces 15143406014579808461

MojoGrimoire.Parse.takenPart 12749311634726336437

MojoGrimoire.Parse.holdTuple 1177538580853310221

MojoGrimoire.Parse.unpackStmt 9565588131742035649

MojoGrimoire.Parse.inferUnpack 15088745130013105469

MojoGrimoire.Parse.targetTy 2412319921592143877

MojoGrimoire.Parse.keptName 16396584142078699758

MojoGrimoire.Parse.keptTarget 3184611081526085671

MojoGrimoire.Parse.keptTargets 6642882339345380342

MojoGrimoire.Parse.starred 1941067134268477518

MojoGrimoire.Parse.unpackError 17483549360440344752

MojoGrimoire.Parse.loopMisfit 822862508132006571

MojoGrimoire.Parse.TyEnv.loopTuple 12798545808436221571
```
