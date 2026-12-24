import VersoManual
import MojoGrimoire.Parse.CollectionArguments
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Subscripts of variables named List or Array: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.indexWord MojoGrimoire.Parse.indexPrefix MojoGrimoire.Parse.indexSpelling MojoGrimoire.Parse.scalarIndex MojoGrimoire.Parse.collectionArgument
*Definition: indices in annotations.* Where a local value hides
`List` or `Array`, a scalar expression can stand in the position
normally occupied by a type argument. Its operands are integer and
Boolean literals and names. Parentheses, negation, addition,
subtraction, multiplication, floor division and remainder have
their ordinary precedence. A bare name can still denote a type.
With both names bound to integers, the inner `Array` in
`List[Array]` is the integer variable. Within a struct, `Self`
in an index designates that struct.
A value index may occur inside another subscript, as in
`Array[List[(i + 1) * 2], 1]`.
:::

:::readable MojoGrimoire.Parse.collectionApplication
*Definition: a collection name used as a variable.* A local `List` or
`Array` is a variable wherever a value is expected, alone or with brackets,
which are a subscript. In `List[i]` with a local `i`, the index is that value.
Likewise `List[1]` and `List[i + 1]` take ordinary value indices,
including on the left of an assignment. In `List[i](a)` the call
applies to the result of that subscript.
A type as an index, the pair in `Array[T, n]`, and the callee in
`List[T](…)` are resolved with the receiver's type. A further index or assignment
still applies to the result of that subscript.
:::

:::readable MojoGrimoire.Parse.openCollection? MojoGrimoire.Parse.appliedValue
*Definition: making a value of a generic type of the library.* `Counter(xs)`,
`Deque(1, 2)`, `LinkedList(1, 2)`, `BinaryHeap()` and `Index(i, j)` need no
types in brackets. `Variant(x)` is outside the grammar, as nothing tells the
other types, and no initializer fits `StaticTuple(x)`. With brackets, as in
`Variant[Int, String](x)`, the call makes a value of that type.
:::

```pins

MojoGrimoire.Parse.openCollection? 6479270898418940303

MojoGrimoire.Parse.appliedValue 7539728933642718645

MojoGrimoire.Parse.indexWord 11446047007549826838

MojoGrimoire.Parse.indexPrefix 8278747558146254767

MojoGrimoire.Parse.indexSpelling 6720754202125658247

MojoGrimoire.Parse.scalarIndex 2170213821397074153

MojoGrimoire.Parse.collectionArgument 9109800686545111925

MojoGrimoire.Parse.collectionApplication 2960108313166383729
```
