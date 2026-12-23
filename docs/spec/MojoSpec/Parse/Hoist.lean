import VersoManual
import MojoGrimoire.Parse.Hoist
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Operands evaluated before their operation" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.Lowering MojoGrimoire.Parse.LowerM MojoGrimoire.Parse.BodyScope.emitBefore MojoGrimoire.Parse.BodyScope.emit MojoGrimoire.Parse.asBlock MojoGrimoire.Parse.hiddenName MojoGrimoire.Parse.BodyScope.heldValue
*Definition: statements before a statement.* A statement may stand for some
statements that run before it, with hidden variables that hold their values,
and then for itself, with a hidden variable moved in place of an expression.
:::

:::readable MojoGrimoire.Parse.BodyScope.hoist MojoGrimoire.Parse.BodyScope.hoistAll MojoGrimoire.Parse.BodyScope.hoistPlace MojoGrimoire.Parse.BodyScope.save MojoGrimoire.Parse.BodyScope.beforeConversions MojoGrimoire.Parse.BodyScope.lowerCall
*Rule: what comes before an operation.* The operands on the left of a
conditional run their calls, and find the elements that they name, before
its condition. The places that they name are read later, once the operation
itself runs. So in `f(g(), x, a if c else b)` the call `g()` comes before
`c`, and the value of `x` is the one that it has after the arm. The arguments
of a call are evaluated in the same way before one of them converts, when a
later one does something, or when they stand in another order than the
parameters: what is left of the call then follows the parameters. In all
these cases the getter of a struct that has a setter too is called with the
operation, and any other getter in its turn, as a call. An element of a list
in a field of a subscript, as in `s[i].xs[j]`, is found in its turn, which
calls the getter. A call that gives a pointer to one of its values keeps that
value first (`BodyScope.keepValues`).
:::

:::readable MojoGrimoire.Parse.BodyScope.keepPlace MojoGrimoire.Parse.BodyScope.keepValue MojoGrimoire.Parse.BodyScope.keepValues MojoGrimoire.Parse.BodyScope.loadKept MojoGrimoire.Parse.BodyScope.keepMethod
*Rule: values that a pointer keeps.* When a call returns a pointer to an
argument that no variable holds, or `Pointer(to=e)` is made of such a value, the
statement first puts the value in a hidden variable. The arguments before it are
evaluated before it. For a subscript `h[i]` of a struct that also has a setter,
the value is made when the operation calls its getters: every argument is
evaluated first, and then each getter is called in its turn.
:::

:::readable MojoGrimoire.Parse.BodyScope.beforeGetters MojoGrimoire.Parse.BodyScope.loadFirst MojoGrimoire.Parse.BodyScope.loadElems MojoGrimoire.Parse.BodyScope.loadLiteral
*Rule: the operands of an operation that calls getters.* Once every operand
is evaluated, the operation takes them in the order of its parameters. At its
turn, a subscript `s[i]` calls its getter, a field `s[i].f` calls the getter
and refers to the field, a `var` parameter copies a place, and a literal is
made. The fields are read last, when the operation runs. A literal takes its
elements in the same two steps: the places and the getters in their turn, and
then the fields of what the getters gave.
:::

```pins
MojoGrimoire.Parse.BodyScope.keepPlace 12010859841681147171
MojoGrimoire.Parse.BodyScope.keepValue 4939265386272208519
MojoGrimoire.Parse.BodyScope.keepValues 9438502034259146932
MojoGrimoire.Parse.BodyScope.loadKept 10170081699583521170
MojoGrimoire.Parse.BodyScope.keepMethod 15110295780551408900

MojoGrimoire.Parse.Lowering 3543609504857354990

MojoGrimoire.Parse.LowerM 7275428072462822051

MojoGrimoire.Parse.BodyScope.emitBefore 15015681054241055662

MojoGrimoire.Parse.BodyScope.emit 2252423798304927725

MojoGrimoire.Parse.asBlock 8552253758788383092

MojoGrimoire.Parse.hiddenName 1428133267957771077

MojoGrimoire.Parse.BodyScope.heldValue 7175709301072156641

MojoGrimoire.Parse.BodyScope.hoist 7377906042832601396

MojoGrimoire.Parse.BodyScope.hoistAll 15250866209090071352

MojoGrimoire.Parse.BodyScope.hoistPlace 16938651019793302734

MojoGrimoire.Parse.BodyScope.save 8539118517495995550

MojoGrimoire.Parse.BodyScope.beforeConversions 2588269269473478498

MojoGrimoire.Parse.BodyScope.lowerCall 15308108453382713759

MojoGrimoire.Parse.BodyScope.beforeGetters 9624427491007572453

MojoGrimoire.Parse.BodyScope.loadFirst 9765373544341475035

MojoGrimoire.Parse.BodyScope.loadElems 12561140612065135271

MojoGrimoire.Parse.BodyScope.loadLiteral 8705287588797506734
```
