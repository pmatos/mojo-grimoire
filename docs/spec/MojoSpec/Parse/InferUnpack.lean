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

:::readable MojoGrimoire.Parse.readsPlace MojoGrimoire.Parse.placesOnly MojoGrimoire.Parse.placeOrPlaces MojoGrimoire.Parse.TyEnv.gotten
*Definition: a value read as a place.* A place is read where it is, except a
subscript of a struct that has a getter by value and no setter, which makes
a value. A tuple literal holds only places when each of its elements is a
place, or such a literal. An element that was read before another one was made
still counts as a place. When the struct has a setter too, `s[i]` is a value
in the literal of an assignment `a, b = s[i], x` and a place in that of
`var a, b = s[i], x`; an element of a list in it, `s[i].xs[0]`, is a value in
both, and a field `s[i].f` is a place in both.
:::

:::readable MojoGrimoire.Parse.Stmt.reads MojoGrimoire.Parse.Expr.reads MojoGrimoire.Parse.Expr.listReads MojoGrimoire.Parse.Place.reads
*Definition: a statement that reads a name itself.* A statement reads the
variables that it names wherever its own expressions are evaluated each time
that it runs: the iterable of a `for` and the condition of an `if` are among
these. The blocks that it holds, the condition of a `while`, the arms of a
conditional expression and the right operand of `and` or `or` are not.
:::

:::readable MojoGrimoire.Parse.takenPart MojoGrimoire.Parse.holdTuple MojoGrimoire.Parse.heldPart MojoGrimoire.Parse.takeApart MojoGrimoire.Parse.bindPart?
*Rule: how the parts are taken.* A value, such as the result of a call, a
transfer `t^` or a literal with some element that is a value, becomes a
tuple of its own, and each element moves out of it. With `var`, the whole
tuple moves once, element by element, and an element whose name a later
statement reads itself is in its variable by that move. The transfer in `var a, b = t^` is that same
move. A place is held by
reference, and each element is copied out of it. A literal of places alone is
built first, and then its elements are copied out of it as out of a place, so
`var a, b = (x, y)` copies `x` and `y` twice each. An inner pattern takes its
element the way the pattern around it takes its own.
:::

:::readable MojoGrimoire.Parse.unpackStmt MojoGrimoire.Parse.inferUnpack
*Rule: a part that no name keeps.* Once a `var` pattern has moved the whole
tuple, it looks at its names in order. An element whose variable no later
statement of the block reads itself moves into it, a second move, and dies
there when the program never names it again. An element
for `_` dies where it is. An element that a setter takes dies once the setter
returns. An element with a pattern of its own is taken apart
at its turn, by the same rule, so its parts move once more. In a pattern
that assigns to places, what no place takes dies with the tuple.
:::

:::readable MojoGrimoire.Parse.targetTy MojoGrimoire.Parse.unpackedTy
*Rule: assigning to places.* `a, b = e` expects $`e` to have the type of the
tuple of its places. A part with a `var` of its own expects no type. The indices of the places are evaluated first, in the
order of the text, and a place inside an element of a list or an array, or
in the result of a call, is found then too. The value $`e` comes next, and
the stores last, from left to right. So `a, b = b, a` swaps two variables.
:::

:::readable MojoGrimoire.Parse.starred MojoGrimoire.Parse.unpackError MojoGrimoire.Parse.misfitsShared MojoGrimoire.Parse.loopMisfit
*Rule: a pattern that does not fit.* With `var` or in a `for`, a tuple with
another number of elements than the pattern has names gives the names no
type, `invalidType`. A value that is no tuple is a `typeMismatch`, and so is
a tuple of another number of elements assigned to places. No element is
bound to the part `*b`.
:::

:::readable MojoGrimoire.Parse.nameElement MojoGrimoire.Parse.TyEnv.loopTuple
*Rule: a pattern in a loop.* In `for a, b in xs`, each name is a reference to
a part of the element that the round visits, and cannot change it.
`for var a, b in xs` copies the parts of a borrowed element into variables,
and moves them out of an element that the loop owns, as `var a, b = e` does
of a value. An element that the loop owns gets its name with no further move
only when a statement of the body reads the name itself.
:::

:::readable MojoGrimoire.Parse.ownParts?
*Rule: a tuple with a view, taken apart.* No tuple holds a view here, so `var a, b = p[0], p[1]` first gives each
element a variable of its own, in order, and then names them. The other elements may be numbers, `Bool`s, texts or
characters. A pattern inside the pattern, and a transfer among the elements, are not covered.
:::

```pins
MojoGrimoire.Parse.Stmt.reads 6865109894917455943

MojoGrimoire.Parse.Expr.reads 7806675975930257149

MojoGrimoire.Parse.Expr.listReads 18377551224028277682

MojoGrimoire.Parse.Place.reads 18206409676629069548

MojoGrimoire.Parse.heldPart 3032723508181287943

MojoGrimoire.Parse.takeApart 15824947142132958965

MojoGrimoire.Parse.bindPart? 18316411152460222027

MojoGrimoire.Parse.Place.names 10250675709531339377

MojoGrimoire.Parse.Expr.names 5886309188891625921

MojoGrimoire.Parse.Expr.listNames 14887453692448243964

MojoGrimoire.Parse.Stmt.names 8221717148056970821

MojoGrimoire.Parse.Stmt.blockNames 2664953716897968439

MojoGrimoire.Parse.readsPlace 5058111691585905246

MojoGrimoire.Parse.placesOnly 4112385039885040919

MojoGrimoire.Parse.placeOrPlaces 8949342649543201570

MojoGrimoire.Parse.takenPart 5487466442820162040

MojoGrimoire.Parse.holdTuple 16019575771288426036

MojoGrimoire.Parse.unpackStmt 6454844125655068998

MojoGrimoire.Parse.inferUnpack 9248615720279241704

MojoGrimoire.Parse.targetTy 15294810718939416578

MojoGrimoire.Parse.starred 12326027838716449392

MojoGrimoire.Parse.unpackError 8742041389806357423

MojoGrimoire.Parse.loopMisfit 11136439607045894142

MojoGrimoire.Parse.TyEnv.loopTuple 7503450506096286831

MojoGrimoire.Parse.nameElement 15834524243015235773

MojoGrimoire.Parse.TyEnv.gotten 570680178991439409

MojoGrimoire.Parse.unpackedTy 15867013448707627636

MojoGrimoire.Parse.misfitsShared 7873279422435335085

MojoGrimoire.Parse.ownParts? 1433537381472760419
```
