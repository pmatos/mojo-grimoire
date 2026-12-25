import VersoManual
import MojoGrimoire.Check.MethodSignature
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.MethodSignature` (ADR-2026-11-15-2030). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "The methods of a list and an array: readable blocks" =>

:::moduleDocs
:::

The methods of a list and of an array, which the standard library declares.

:::readable MojoGrimoire.Check.seqElem
*Definition: compared elements.* The element types that the comparison of
two sequences covers are $`\mathsf{Int}`, $`\mathsf{Bool}`, `String`, `None`, thin
function types, and arrays and lists of them. Function values and `None`
fail the comparison constraint even when the method is called by name. An element type that holds a struct is not yet
specified.
:::

:::readable MojoGrimoire.Check.sliceSig MojoGrimoire.Check.sliceMethod MojoGrimoire.Check.sliceOn MojoGrimoire.Check.contiguousMethod
*Definition: the signature of a slice.* A slice of a list of $`t` takes
the list `read`, and each written part as a `read` argument: an
$`\mathsf{Int}`, or `None` or an optional $`\mathsf{Int}` when it has that
type. A part that no getter takes has no type that fits it. A strided slice gives a list of $`t`, and a
contiguous slice a view of the elements, whose origin is the list. An assignment to a slice has the
same parameters and gives $`\mathsf{None}`.
:::

:::readable MojoGrimoire.Check.listInitElem MojoGrimoire.Check.evaluatedReceiver MojoGrimoire.Check.builtOperands MojoGrimoire.Check.receiverEvaluated
*Definition: an explicit initialization.* A call of
$`\mathtt{\_\_init\_\_}` on a value of type $`\mathsf{List}[u]`
builds a new list of $`u`. Its one argument supplies the elements and
is passed by `ref`, as in $`\mathsf{List}[u](e)`.
A list or range initializer evaluates its receiver only when that
receiver holds a subscript or a transfer. Since a range passes by
value, `r^.__init__(…)` has the same receiver as `r.__init__(…)`.
Other methods evaluate their receivers.
:::

:::readable MojoGrimoire.Check.extendSpanLength MojoGrimoire.Check.unsetResize MojoGrimoire.Check.listMethodName MojoGrimoire.Check.searchResult
A call of `extend` with an array carries its length in the overload name.
A failed call of any overload reports the name `extend`.
The `None` stop of `index` likewise keeps the name `index`, and `resize` with
`unsafe_uninit_length` alone the name `resize`. A successful
list search supplies a fresh integer location with either stop form.
:::

:::readable MojoGrimoire.Check.iteratorMethod
*List iterators.* A call of `__iter__()` on a list borrows it for
forward traversal. A transfer of the receiver selects the consuming
overload. The reverse method `__reversed__()` always borrows.
A borrowed iterator can be copied. Each copy keeps the same origin.
The consuming iterator owns the remaining elements and cannot be copied.
Neither method takes arguments. An extra argument matches no overload
of the forward method and gives the wrong arity for the reverse one.
Neither bare method name forms a closure.
:::

:::readable MojoGrimoire.Check.storageMethod MojoGrimoire.Check.boundListMethod MojoGrimoire.Check.listMethod
*Definition: the methods of a list.* The methods of a list of $`t` depend
on the number $`n` of arguments of the call. `append` takes one `var`
argument of type $`t` and gives $`\mathsf{None}`, and `pop` gives a $`t`,
a generic result: with $`n = 0`, `pop` takes no argument; with any other
$`n`, it takes one `read` argument `i` of type $`\mathsf{Int}`. `pop` has
several overloads, so a call with two arguments fits none of them.
`capacity()` reads its list and gives an `Int`. The method `reserve`
takes its list `mut` and one `Int` named `capacity` by `read`, and
gives `None`. A bare name of either method cannot form a closure.
The same holds for the following eight methods, all returning `None`.
`_realloc(new_capacity)` and `_grow_amortized(min_capacity)` take
the list by `mut` and an `Int` by `read`. The method
`_unchecked_grow(new_length, fill)` takes the list by `mut` and reads
an `Int` and a copyable element. The four annotation methods read
the list. Both `_annotate_new()` and `_annotate_delete()` take no
argument. The method `_annotate_increase(n)` reads an `Int` with
default value 1 and `_annotate_shrink(old_size)` reads a required
`Int`. The method `_unsafe_assume_destroyed_and_deallocate()` takes
the list by `deinit` and no other argument.
`extend` takes the list `mut` and gives `None`. One overload consumes
another list of the same type. A second reads an array as a span of
elements of that type, which must be copyable. For a list of `Int`s, a
third overload takes a single `Int`.
`insert` takes a `read` $`\mathsf{Int}` and a `var` $`t`, and `clear` and
`reverse` take nothing; `swap_elements` takes two `read`
$`\mathsf{Int}`s, `shrink` one, `unsafe_set` a `read` $`\mathsf{Int}` and
a `var` $`t`, and `resize` a `read` $`\mathsf{Int}` and a `read` $`t`;
each gives $`\mathsf{None}`. These change the list, and take it `mut`. The
two steps of `sort`, a move of one element and an exchange of two, take it by
`ref`: they leave the list itself as it is.
`__deinit__` takes nothing but its list, by `deinit`, and gives
$`\mathsf{None}`. `__init__` takes no list, and gives a new list of
$`t`; its argument is that of a new list (`checkListSource`).
`resize` has several overloads, and exists only for elements that can be
copied. The one that takes `unsafe_uninit_length`, a `read` $`\mathsf{Int}`, exists for
elements of any type.
`__len__` gives an $`\mathsf{Int}` and `__bool__` a $`\mathsf{Bool}`,
`count` and `__contains__` take one `read` $`t` and give an
$`\mathsf{Int}` and a $`\mathsf{Bool}`, and `__getitem__` and `unsafe_get`
take a `read` $`\mathsf{Int}` and give a generic $`t`; these take the
list `read`. The raising method `index` takes the element by
`read` and zero, one or two integer bounds and gives an `Int`.
A stop of type `None` also selects the end of the list.
It requires equality. `count` and `__contains__` require an `Equatable` element
type and a `Copyable` element for list iteration. A call of `__getitem__` with one argument is the
subscript of the list. A call of `unsafe_get` with an $`\mathsf{Int}`
index gives a reference to the element, even for a negative constant.
A one-element integer literal supplies the integer it contains. The
bounds check runs when the reference is formed. A copy of the value
still requires an implicitly copyable element.
`byte_length`, named with the size of the element type
(`byteLengthName`), gives an $`\mathsf{Int}` and takes the list `read`.
The hidden methods `$take` and `$put` of the lists that hold the elements of
a collection have the signatures of `pop` and `insert`.
A slice is also a method of the list, with the signature above.
:::

:::readable MojoGrimoire.Check.arrayMethod
*Definition: the methods of an array.* For an array of $`k` elements of
type $`t`, `__len__` and `__contains__` take the array `read`.
`__len__` gives an $`\mathsf{Int}`, and `__contains__` takes a `read` $`t`
and gives a $`\mathsf{Bool}`, when the element type conforms to `Equatable`.
The array search needs no copy. `__getitem__` takes the array `ref` and
an index and returns a reference into the array. `unsafe_get` also takes
the array `ref` and returns a reference into it. Its index may be of any
`Indexer` type and is passed by reference and immutably, so it may not
alias a mutably passed array. `concat`, named with the size $`j` of its
argument, takes the array and an array of $`j` elements of type $`t`, both
`deinit`, and gives an array of $`k + j` elements of type $`t`. A `for`
over an array goes through its elements as one over a list does: it borrows
an array in a place, and takes any other array. `reversed` borrows it to go
through it from its last element. `deinit_with` takes out its elements one by
one, the first one first.
A contiguous slice of an array gives a view, and it has no strided slice.
:::

:::readable MojoGrimoire.Check.seqMethod MojoGrimoire.Check.seqMethodSig
*Definition: the comparison methods a sequence has.* An array has the six
comparisons `__lt__`, `__le__`, `__gt__`, `__ge__`, `__eq__` and `__ne__`,
and a list `__eq__` and `__ne__`, when its element type is one that the
specification compares (`seqElem`), or a pointer. Each of these methods takes its
receiver and its operand by reference, and gives a $`\mathsf{Bool}`.
:::

:::readable MojoGrimoire.Check.overloaded
*Methods with several overloads.* A list overloads `pop`, `resize`
and `extend`. Lists and arrays also overload `__getitem__`, which
an index or a slice calls. A range overloads `__init__`. Their
misfits give `noMatchingMethod`, naming `__getitem__` for a slice.
An index of an `Int` or of a range reports its misfit as an ordinary
call does.
A view overloads `__getitem__` too.
So does a pointer every method but `__add__`, `__sub__`, `unsafe_free` and `ptr`. A call of
`unsafe_alloc` reports its misfit as an ordinary call does.
:::

:::readable MojoGrimoire.Check.copySig
*Definition: the signature of copy.* The method `copy` of a value of type
$`t` takes its receiver `read` and gives a $`t`; it takes nothing else.
:::

:::readable MojoGrimoire.Check.holdsCompared MojoGrimoire.Check.ordersPointers MojoGrimoire.Check.listEquality?
*Definition: `==` of lists of views of a text and of pointers.* A list of such views or of pointers, or of lists of them,
has `==` and `!=`. The elements are compared in order, up to the first pair that
differs. Arrays of pointers have an order too. How other lists are compared, the section on the operations of lists says.
:::

```pins
MojoGrimoire.Check.storageMethod 2622317862764939136

MojoGrimoire.Check.iteratorMethod 9512558453321228018

MojoGrimoire.Check.boundListMethod 3397114633359605273

MojoGrimoire.Check.seqMethod 1599018503581814745

MojoGrimoire.Check.seqMethodSig 17809034691420026364

MojoGrimoire.Check.copySig 15848224463173480907

MojoGrimoire.Check.seqElem 2829132110917529113

MojoGrimoire.Check.extendSpanLength 11851466956067629482

MojoGrimoire.Check.listMethodName 3084274471031145218

MojoGrimoire.Check.listMethod 15688965739414814923


MojoGrimoire.Check.arrayMethod 16402134994939403432

MojoGrimoire.Check.listInitElem 13576042242949269723

MojoGrimoire.Check.evaluatedReceiver 12192757409214713220

MojoGrimoire.Check.builtOperands 17913066749979275584

MojoGrimoire.Check.receiverEvaluated 15148698533501170200

MojoGrimoire.Check.sliceSig 7177242805488834335

MojoGrimoire.Check.sliceMethod 3811670896832872419

MojoGrimoire.Check.overloaded 4588884287701633072

MojoGrimoire.Check.searchResult 15417910524641674734

MojoGrimoire.Check.sliceOn 15613469117265028076

MojoGrimoire.Check.contiguousMethod 14371442504336860805

MojoGrimoire.Check.holdsCompared 14555022586691915999

MojoGrimoire.Check.listEquality? 12654575975683306315

MojoGrimoire.Check.ordersPointers 624983231141176236

MojoGrimoire.Check.unsetResize 5078503175235477219
```
