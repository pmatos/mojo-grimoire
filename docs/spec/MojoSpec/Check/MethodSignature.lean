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

#doc (Manual) "Signatures and the methods of a list and an array: readable blocks" =>

:::moduleDocs
:::

What a call needs to know of what it calls, and the methods of a list and
of an array, which the standard library declares.

:::readable MojoGrimoire.Core.Misbinding.error
*Rule: the error of arguments that do not bind.* A missing argument and a
positional argument too many are `arityMismatch`, and a keyword that fills no
parameter is `unexpectedKeyword`.
:::

:::readable MojoGrimoire.Check.Signature MojoGrimoire.Check.Signature.allParams MojoGrimoire.Check.funSig MojoGrimoire.Check.isView MojoGrimoire.Check.originParam
*Definition: signatures.* What a call needs to know of what it calls is
its signature: the parameter that takes a method's receiver, absent for a
function or a construction; its other parameters; its result; for a result
that is a reference, the parameters it points into; and whether the result
has a generic type, which Mojo builds in place whatever type it stands
for. An `out` result has no origin. Remove it from the parameters
before assigning the first remaining parameter to a method's receiver.
For example, `def get(out r: Int, t: T)` and `def get(t: T, out r: Int)`
both take `t` as receiver and return an integer.
A result that is a view points into parameters as a reference does. A result
with the origin of a parameter that is a view can change what the argument
can change.
:::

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

:::readable MojoGrimoire.Check.extendSpanLength MojoGrimoire.Check.listMethodName MojoGrimoire.Check.searchResult
A call of `extend` with an array carries its length in the overload name.
A failed call of any overload reports the name `extend`.
The `None` stop of `index` likewise keeps the name `index`. A successful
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
each gives $`\mathsf{None}`. These change the list, and take it `mut`.
`__deinit__` takes nothing but its list, by `deinit`, and gives
$`\mathsf{None}`. `__init__` takes no list, and gives a new list of
$`t`; its argument is that of a new list (`checkListSource`).
`resize` has several overloads, and exists only for elements that can be
copied.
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
an array in a place, and takes any other array.
A contiguous slice of an array gives a view, and it has no strided slice.
:::

:::readable MojoGrimoire.Check.seqMethod MojoGrimoire.Check.seqMethodSig
*Definition: the comparison methods a sequence has.* An array has the six
comparisons `__lt__`, `__le__`, `__gt__`, `__ge__`, `__eq__` and `__ne__`,
and a list `__eq__` and `__ne__`, when its element type is one that the
specification compares (`seqElem`). Each of these methods takes its
receiver and its operand by reference, and gives a $`\mathsf{Bool}`.
:::

:::readable MojoGrimoire.Check.rangeMethodBuilder MojoGrimoire.Check.boundRangeMethod MojoGrimoire.Check.rangeMethod
*Range methods.* The methods `copy` and `__iter__` each return a copy of the range.
The method `__len__` reads the range, takes no other arguments and
returns an `Int` regardless of the element type.
The method `__next__` takes a mutable receiver and no other arguments.
Its result has the scalar type of the range. The method `__getitem__`
reads the range and an `Int` index and gives a value of that same scalar type.
A call of `__init__` takes the bounds of the receiver's form, with an
optional `idx` for the
strided form, and returns a new range. The result of `__deinit__`
is `None`.
:::

:::readable MojoGrimoire.Check.overloaded
*Methods with several overloads.* A list overloads `pop`, `resize`
and `extend`. Lists and arrays also overload `__getitem__`, which
an index or a slice calls. A range overloads `__init__`. Their
misfits give `noMatchingMethod`, naming `__getitem__` for a slice.
An index of an `Int` or of a range reports its misfit as an ordinary
call does.
A view overloads `__getitem__` too.
:::

:::readable MojoGrimoire.Check.copySig
*Definition: the signature of copy.* The method `copy` of a value of type
$`t` takes its receiver `read` and gives a $`t`; it takes nothing else.
:::

```pins
MojoGrimoire.Check.storageMethod 15638162496742643445

MojoGrimoire.Check.iteratorMethod 12403623333252532592

MojoGrimoire.Check.boundRangeMethod 4997965100385643266

MojoGrimoire.Check.boundListMethod 1099747018193951242

MojoGrimoire.Check.seqMethod 1827077537117777812

MojoGrimoire.Check.seqMethodSig 13330448709104539999

MojoGrimoire.Check.copySig 2490878541917124696

MojoGrimoire.Check.Signature 2300470404853162033

MojoGrimoire.Check.Signature.allParams 4206249027805521377

MojoGrimoire.Check.funSig 5461361956484039449

MojoGrimoire.Check.seqElem 15130606408597958754

MojoGrimoire.Check.extendSpanLength 9463736149467826760

MojoGrimoire.Check.listMethodName 14774910742822825947

MojoGrimoire.Check.listMethod 9219380091966865429

MojoGrimoire.Check.arrayMethod 6275208692339738573

MojoGrimoire.Check.listInitElem 11680703850057932548

MojoGrimoire.Check.evaluatedReceiver 8517119212576591818

MojoGrimoire.Check.builtOperands 9626023060255271777

MojoGrimoire.Check.receiverEvaluated 16333347895382566542

MojoGrimoire.Check.sliceSig 17284060654612498412

MojoGrimoire.Check.sliceMethod 15262835995386768801

MojoGrimoire.Check.rangeMethod 6985041296482454891

MojoGrimoire.Check.rangeMethodBuilder 13162397205006623860

MojoGrimoire.Check.overloaded 16580772971760937214

MojoGrimoire.Check.searchResult 12669459475045216727

MojoGrimoire.Core.Misbinding.error 10880656259666862918

MojoGrimoire.Check.isView 10567771383569045321

MojoGrimoire.Check.originParam 15356353706413404549

MojoGrimoire.Check.sliceOn 14371443195622588370

MojoGrimoire.Check.contiguousMethod 10666664097067779963

```
