import VersoManual
import MojoGrimoire.Parse.StaticTupleTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What static tuples have" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.staticElement
*Rule: the elements.* The elements of a static tuple are of a type whose values
are held in registers and copied implicitly: a number, a `Bool`, a
`StaticString`, a pointer, another static tuple, a tuple or an optional value of
such types, or a struct that says so. For any other type, such as `String`, the
type is an error where it is written.
:::

:::readable MojoGrimoire.Parse.staticTupleSource
*Rule: reading and storing an element.* `t[i]` is a copy of an element, and
`t[i] = x` stores a value in its place. Nothing refers to an element. A static
tuple is copied implicitly, as a number is, and `len` gives the number of its elements.
:::

:::readable MojoGrimoire.Parse.staticEqualSource MojoGrimoire.Parse.staticOrderSource MojoGrimoire.Parse.staticWriterSource
*Rule: comparing and printing.* Two static tuples of one type are equal when
all elements are. The first place where the elements differ decides their
order. Both need elements that can be compared so. It prints as its elements in
parentheses, with no comma after a single one: `(4)`.
:::

:::readable MojoGrimoire.Parse.staticTupleDecl
*Definition: the struct of a type of static tuples.* It has what the text gives
for its elements, and holds them in an array that no program can name.
:::

:::readable MojoGrimoire.Parse.indexListSource MojoGrimoire.Parse.indexListDecl MojoGrimoire.Parse.storedIndex MojoGrimoire.Parse.storedIn MojoGrimoire.Parse.shownIndex
*Rule: what a list of indices has.* `+`, `-`, `*` and `//` work place by place,
between two lists of one length. `a < b` holds when it does at *every* place, and
so do `<=`, `>` and `>=`. So neither of `Index(1, 5)` and `Index(3, 5)` is less
than the other. It prints like a tuple, with a comma after a single element:
`(4,)`. `flattened_length` is the product of the elements, `reverse` turns
their order around, and `get_row_major_strides` gives for each place the
product of the elements after it.

The elements are `Int`s in every such list. One whose numbers are of the type $`t`
converts each to $`t` before it stores it, so `IndexList[1, element_type=DType.uint8](300)`
holds 44. A list of `UInt32`s writes a number as the `Int32` with the same bits.
:::

:::readable MojoGrimoire.Parse.indexCast?
*Definition: the conversion as a call.* `i.cast[t]()` calls the function for the type
of $`i` and that of the result, `IndexList[n, element_type=t]`.
:::

:::readable MojoGrimoire.Parse.indexCount? MojoGrimoire.Parse.indexListFrom
*Rule: what becomes a list of indices.* Where an `IndexList[n]` is expected, a
list literal gives its first $`n` elements and a tuple of `Int`s all of them. A tuple of
another length is an error of the instantiation, `violatedConstraint`.
:::

```pins
MojoGrimoire.Parse.staticElement 11924551243007392593

MojoGrimoire.Parse.staticTupleSource 8900301583185996815

MojoGrimoire.Parse.staticEqualSource 13468656714140558053

MojoGrimoire.Parse.staticOrderSource 2894528523819012867

MojoGrimoire.Parse.staticWriterSource 9428281877540392857

MojoGrimoire.Parse.staticTupleDecl 18167396152998609895

MojoGrimoire.Parse.indexListSource 10342868809570459644

MojoGrimoire.Parse.indexListDecl 2512393297610836133

MojoGrimoire.Parse.indexCount? 16132343093453655593

MojoGrimoire.Parse.indexListFrom 17380205151247471683

MojoGrimoire.Parse.storedIndex 18110001895633749022

MojoGrimoire.Parse.storedIn 9175961610483393883

MojoGrimoire.Parse.shownIndex 6791852236220766301

MojoGrimoire.Parse.indexCast? 11858257354328922529
```
