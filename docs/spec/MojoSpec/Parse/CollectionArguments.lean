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
`Array` is a variable wherever a value is expected. Its brackets are a
subscript. In `List[i]` with a local `i`, the index is that value.
Likewise `List[1]` and `List[i + 1]` take ordinary value indices,
including on the left of an assignment. In `List[i](a)` the call
applies to the result of that subscript.
A type as an index, the pair in `Array[T, n]`, and the callee in
`List[T](…)` are resolved with the receiver's type. A further index or assignment
still applies to the result of that subscript.
:::

```pins

MojoGrimoire.Parse.indexWord 10260464015846497986

MojoGrimoire.Parse.indexPrefix 17518326589711628852

MojoGrimoire.Parse.indexSpelling 8265396238364557984

MojoGrimoire.Parse.scalarIndex 11567165398637759224

MojoGrimoire.Parse.collectionArgument 10326537596596002437

MojoGrimoire.Parse.collectionApplication 7835032355407247651
```
