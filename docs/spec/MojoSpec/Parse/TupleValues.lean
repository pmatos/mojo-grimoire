import VersoManual
import MojoGrimoire.Parse.TupleValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Tuple values" =>

:::moduleDocs
:::

How a tuple literal gets its type, and which place an index into a tuple
is.

:::readable MojoGrimoire.Parse.tupleLiteral MojoGrimoire.Parse.fitsElement
*Rule: the type of a tuple literal.* Where a type of tuples of as many
elements is expected, each element takes the type of its place, as if
assigned to a variable of that type. So
`var t: Tuple[Float64, List[Int]] = (1, [2])` makes a `Float64` and a
list. An element that is a subscript read late is then read in its turn.
Everywhere else, and where an element does not fit its place, each
element keeps the type that it has on its own, and these types make the
type of the tuple: `(1, "a")` is a `Tuple[Int, String]`. An element with no
type leaves the literal without one. A member `.a` has no type here, and the literal then fits no
initializer, `noMatchingInit`. No tuple holds the name of several
functions: it fits no initializer. Nor does a value that is not `Movable`.
:::

:::readable MojoGrimoire.Parse.unmoved
*Rule: a value that cannot move fits no tuple.* `(1, x^)` with a value of a type that is not `Movable` is a call that no
initializer fits, and not an error of the transfer `x^`. The same holds of `deinit(x^)`.
:::

:::readable MojoGrimoire.Parse.eagerValue
*Definition: the value of a setter.* The value $`v` of $`q[i] = v` is
read as it is evaluated, before the getters of the subscripts read late
in $`i`, as Mojo does: a subscript read late there is a call of
its getter as a method.
:::

:::readable MojoGrimoire.Parse.argumentTy
*Rule: an argument without an expected type.* An argument that is a tuple literal
is made before it is passed, so its elements take the types that they have
on their own. A parameter of the type `Tuple[Int, Float64]` rejects
`(1, 2)`. An argument that is a conditional is typed without the parameter's
type too: its arms decide its type (see conditional expressions). Where a view is
taken, the list that the conditional chooses is converted to a view of it,
unless an arm is a list literal.
:::

:::readable MojoGrimoire.Parse.typeElement
*Rule: types as elements.* The name of a type is no value: a literal that
holds one fits no initializer of a tuple.
:::

:::readable MojoGrimoire.Parse.tupleCreation MojoGrimoire.Parse.defaultElement
*Rule: a construction.* `Tuple[A, B](x, y)` gives $`x` and $`y` the types
$`A` and $`B`. `Tuple[A, B]()` gives each element the value that its type
has by default: zero, `False`, an empty string or list, or what the
initializer of a struct makes with no arguments. It is rejected when some
element's type has no default.
:::

:::readable MojoGrimoire.Parse.bracedElements?
*Rule: braces where a tuple or an array is expected.* `{x, y}` is the tuple `(x, y)` where a tuple of
two elements is expected, each with the type of its place, and `{}` is the tuple of the defaults. An
array is made of `{}` alone, with the default in every place.
:::

:::readable MojoGrimoire.Parse.tupleConversion
*Rule: `len` and `Tuple` on tuples.* `len(t)` is the number of elements in
the type of $`t`. For a value $`x` of a struct that conforms to `Sized` or `SizedRaising`,
`len(x)` is `x.__len__()`, and so it is for a dictionary. `Tuple(x, y)` makes the tuple that `(x, y)` makes where
no type is expected.
:::

:::readable MojoGrimoire.Parse.constIndex MojoGrimoire.Parse.tupleElement
*Rule: an index into a tuple.* In $`t[K]` the index is an `Int` known before
the program runs: a literal or arithmetic on literals. The element is then
a place of the type at position $`K`. An index that reads a variable, a
parameter, a field or an element is no such value, even when all elements
have one type.
:::

```pins
MojoGrimoire.Parse.constIndex 15160607002717451898

MojoGrimoire.Parse.bracedElements? 4739302430371764603

MojoGrimoire.Parse.tupleLiteral 17932263849894749414

MojoGrimoire.Parse.fitsElement 15196590554618663583

MojoGrimoire.Parse.eagerValue 1572428613051718611

MojoGrimoire.Parse.argumentTy 7097360100634028975

MojoGrimoire.Parse.typeElement 18379144873098302953

MojoGrimoire.Parse.tupleCreation 8127122411788921716

MojoGrimoire.Parse.defaultElement 12078129609326136751

MojoGrimoire.Parse.tupleConversion 3298605651704240051

MojoGrimoire.Parse.tupleElement 6989080690362939049

MojoGrimoire.Parse.unmoved 4671460955390758360
```
