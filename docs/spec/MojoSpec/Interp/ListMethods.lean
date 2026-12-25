import VersoManual
import MojoGrimoire.Interp.ListMethods
import MojoGrimoire.Interp.Range
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Interp.ListMethods` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails when
the Lean changes under it.
-/

#doc (Manual) "The methods of a list: readable blocks" =>

:::moduleDocs
:::

The methods of a list that reorder, empty or read its elements, beside
`append` and `pop`. Each runs once its arguments are evaluated, on the
list its receiver locates.

:::readable MojoGrimoire.Interp.sideOf MojoGrimoire.Interp.seqElem MojoGrimoire.Interp.elementsEqual
*Definition: equal elements.* An operand of an equality is a value, and
the place that it is read from when it is one: a field or an element of
a place is the place below it. Two elements of a list are equal as their
`__eq__` says. Two $`\mathsf{Int}`s, two $`\mathsf{Bool}`s or two Strings
are equal when they hold the same value, two pointers when they hold the same address, and two arrays or two lists
are equal when they have the same length and equal elements in order. A list read from the same place
on both sides is equal to itself, and none of its elements is compared,
so `a == a` calls no `__eq__` of the elements of a list field of `a`. An
array compares its elements all the same. A search calls the struct
element's `__eq__` with the element as receiver. When comparing two
sequences for equality, a differing element pair is detected by `__ne__`.
A struct's method that borrows both operands borrows the places they are
read from, so a list that it compares with itself is equal to itself too.
:::

:::readable MojoGrimoire.Interp.compareFields
*Derived equality.* Test the fields of the two operands in declaration
order, each as its declared type says. Stop with `False` at the first
pair whose `__ne__` gives `True`. If no pair differs, including when
there are no fields, give `True`.
:::

:::readable MojoGrimoire.Interp.readsInPlace MojoGrimoire.Interp.listOperand MojoGrimoire.Interp.sideOfResult MojoGrimoire.Interp.loadResult MojoGrimoire.Interp.listArgRank MojoGrimoire.Interp.listArgs
*Definition: the arguments of a list method.* The element that `index`, `count`,
`__contains__`, `resize` and `_unchecked_grow` take `read` is read as the argument of a
comparison method called by name: $`p\hat{}` borrows $`p`, which keeps
its value. An array passed to `extend` is borrowed the same way. A
temporary array made for this call is destroyed after the call, as is
a temporary struct or list made for `resize`, `_unchecked_grow`, `index`, `count` or `__contains__`.
For `index`, evaluate the arguments before reading their places. A
bound may change the value of an earlier argument. A temporary search
value is destroyed even when a bound raises or there is no match.
A getter may produce that temporary before a later bound is read. If
the search value is a literal still being built, its completed element
temporaries die in reverse order of creation.
An argument that is a place, or a returned reference, keeps that place,
so `xss.count(xss[0])` finds `xss[0]` equal to itself without comparing
its elements. The same holds for what the getter of a subscript read late
returns: `ss.count(g[7])` destroys the struct that `g[7]` makes after the
call, and a reference that the getter returns keeps its place.

The arguments of every list method are operands, evaluated in order and
read once all of them are evaluated: the getters of the subscripts read late are
called and the literals built first, in order, then the others are read, and a transferred place moves last. An $`\mathsf{Int}` written as a
one-element literal of a place is read in its turn among the subscripts
read late: in `xs.insert([k], r[k])`, `k` is read before the getter of
`r[k]` changes it. In
`xs.insert(r[1], say(7))`, where `r[1]` is a subscript read late, `say` is
called before the getter. In `xs.resize(m[3], m.a)`, where the getter
changes `m.a`, the fill is the new `m.a`. The bounds of a slice with a step
are read in their order instead: in `xs[k:r[k]:1]`, `k` is read before the
getter of `r[k]` changes it.
:::

:::readable MojoGrimoire.Interp.newLength
*Bounds on storage requests.* Negative lengths and capacities requested
by the private growth methods, `resize` or `shrink` fail with an index
out of bounds. A shrink cannot add elements. A reallocation must fit
the live elements and unchecked growth cannot remove them.
:::

:::readable MojoGrimoire.Interp.listMethodRun
*Definition: running a list method.* `extend` appends the elements of
another list in order, moving them without destroying them. It copies
the elements of an array in order and leaves the array unchanged. On a
list of `Int`s the scalar overload appends its argument as one element.
A borrowed list iterator keeps the location of the list. Traversal
snapshots the length and visits one element location per step, starting
at the front for `__iter__()` or the back for `__reversed__()`. An
iterator made by `xs^.__iter__()` takes the storage of `xs`. A loop over
an array has an iterator of the same kinds. Each
step removes the first element and gives ownership to the loop body.
`capacity()` gives the number of allocated slots. A call of `reserve(n)`
raises that number to `n` if larger. It changes neither the elements nor
the length. In particular a negative request has no effect. The call
still requires a mutable list and invalidates references to elements.
A call of `_realloc(n)` moves the elements into exactly `n` slots.
The method `_grow_amortized(n)` leaves sufficient capacity alone.
Otherwise it takes the greater of twice the capacity and the request.
The method `_unchecked_grow(n, fill)` grows capacity by that rule and
appends independent copies of the fill up to the new length. It cannot
shorten the list. Negative requests and reallocations below the length
fail with an index out of bounds.
The four annotation methods mark storage boundaries without changing
the list's length, capacity or elements. Their arguments are evaluated.
The method `_unsafe_assume_destroyed_and_deallocate()` consumes the
list and releases storage without destroying elements. It fails with
an index out of bounds if any live element still needs destruction.
`insert(i, v)` puts $`v` before the
element at index $`i`, or at the end when $`i` is the length; any other
index, a negative one included, stops the program with an index out of
bounds. `clear()` and `__deinit__()` empty the list, then destroy its
elements, the first first. `reverse()` reverses the order of the elements. `__len__()` gives
the number of elements, and `__bool__()` whether there is one.
`index(v, start, stop)` gives the first index of an element equal to
`v` from `start` inclusive to `stop` exclusive. A negative bound counts
from the end. Clamp each bound to the interval from zero to the length.
Omitting the start selects zero. Omitting the stop or giving `None`
selects the length. An empty interval or a search with no match raises
`ValueError: Given element is not in list`.
`count(v)` gives the number of elements equal to $`v`, and
`__contains__(v)` whether there is one, comparing the elements in order
and stopping at the first that is equal. `swap_elements(i, j)` swaps the
elements at $`i` and $`j`. `shrink(n)` keeps the first $`n` elements and
destroys the others, the first first. `resize(n, v)` does so too when
$`n` is at most the length, and otherwise appends copies of $`v` until
the list has $`n` elements, as many as the call's fuel allows. `unsafe_get(i)` gives the element at $`i`, and an array's a reference
to it,
and `unsafe_set(i, v)` puts $`v` there and destroys the element it
replaces. `byte_length()`, named with the size $`k` of an element, gives
the number of elements times $`k`, wrapped to an $`\mathsf{Int}`. An index out of the list, or a length out of range, stops the
program with an index out of bounds. A slice runs as a strided slice (`stridedSlice`). Any other method runs as for
`append` and `pop`.
The hidden `$take(i)` and `$put(i, v)` do what `pop(i)` and `insert(i, v)` do, without
running the move initializer of an element.
A copy that a method adds to the list is made by the copy initializer of the
element. A change of the capacity moves the elements to new memory
(`Value.refilled`), so an address of one from before leads to nothing.
:::

:::readable MojoGrimoire.Interp.listInit (pin := MojoGrimoire.Interp.listSource)
*Rule: an explicit initialization.* $`p.\mathsf{\_\_init\_\_}(e)` on a
list $`p` gives the new list that $`\mathsf{List}[u](e)` gives, and the
empty list with no argument. A range source gives the list of the
elements in its snapshot. A receiver with a subscript or a transfer is
located first, with its indices and their effects. Any other receiver is
not used. The receiver is left as it is.
:::

:::readable MojoGrimoire.Interp.builtinMethod
*Definition: a built-in method.* A method of a range, called on a place
whose type is a range, runs as a range's method does, with its receiver
located and its arguments read; `__init__` of a list builds it from its
source. Any other method is none of these.
:::

:::readable MojoGrimoire.Interp.listCall
*Definition: a call of a list method.* A call of a method of a list reads
its arguments, ends the places the call ends, runs the method with the moves
of the elements around it (`withMoves`), releases
what the call made, and last destroys the values that its arguments
made. The equality of two lists or arrays of structs, tuples or optional values compares
their elements in order, up to the first difference. A span that extends the list is copied once the list has room.
:::

```pins
MojoGrimoire.Interp.listSource 4284698888772420725

MojoGrimoire.Interp.listCall 17592268172547063578

MojoGrimoire.Interp.elementsEqual 9391821137548418686

MojoGrimoire.Interp.listArgs 4914360506276527144

MojoGrimoire.Interp.listMethodRun 3393439934795405844

MojoGrimoire.Interp.newLength 8366484751166757212

MojoGrimoire.Interp.readsInPlace 4130973532077343242

MojoGrimoire.Interp.listOperand 2798658752354271872

MojoGrimoire.Interp.sideOfResult 11588326048955181096

MojoGrimoire.Interp.loadResult 18208860377834455763

MojoGrimoire.Interp.listArgRank 11239822848947925259

MojoGrimoire.Interp.listInit 17576865909729324182

MojoGrimoire.Interp.compareFields 10616271666352481800

MojoGrimoire.Interp.sideOf 7326291352441085577

MojoGrimoire.Interp.seqElem 1287509899453021822

MojoGrimoire.Interp.builtinMethod 6191851971916492226
```
