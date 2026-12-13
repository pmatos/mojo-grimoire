import VersoManual
import MojoGrimoire.Interp.ListMethods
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

:::readable MojoGrimoire.Interp.elementsEqual
*Definition: equal elements.* Two elements of a list are equal as their
`__eq__` says: two $`\mathsf{Int}`s or two $`\mathsf{Bool}`s when they
hold the same value, and two arrays or two lists when they have the
same length and equal elements in order. A search calls the struct
element's `__eq__` with the element as receiver. When comparing two
sequences for equality, a differing element pair is detected by `__ne__`.
:::

:::readable MojoGrimoire.Interp.compareFields
*Derived equality.* Test the fields of the two operands in declaration
order. Stop with `False` at the first pair whose `__ne__` gives `True`.
If no pair differs, including when there are no fields, give `True`.
:::

:::readable MojoGrimoire.Interp.resizeArg MojoGrimoire.Interp.listArgs
*Definition: the arguments of a list method.* The element that `count`,
`__contains__` and `resize` take `read` is read as the argument of a
comparison method called by name: $`p\hat{}` borrows $`p`, which keeps
its value. An array passed to `extend` is borrowed the same way. A
temporary array made for this call is destroyed after the call, as is
a temporary struct or list made for `resize`, `count` or `__contains__`. The arguments of the other
methods are evaluated in order.
:::

:::readable MojoGrimoire.Interp.newLength
*Definition: a new length.* The length that `shrink` or `resize` gives a
list stops the program with an index out of bounds when it is negative,
and, for `shrink`, when it is beyond the length of the list.
:::

:::readable MojoGrimoire.Interp.listMethodRun
*Definition: running a list method.* `extend` appends the elements of
another list in order, moving them without destroying them. It copies
the elements of an array in order and leaves the array unchanged. On a
list of `Int`s the scalar overload appends its argument as one element.
`insert(i, v)` puts $`v` before the
element at index $`i`, or at the end when $`i` is the length; any other
index, a negative one included, stops the program with an index out of
bounds. `clear()` and `__deinit__()` empty the list, then destroy its
elements, the first first. `reverse()` reverses the order of the elements. `__len__()` gives
the number of elements, and `__bool__()` whether there is one.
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
:::

:::readable MojoGrimoire.Interp.listInit
*Rule: an explicit initialization.* $`p.\mathsf{\_\_init\_\_}(e)` on a
list $`p` gives the new list that $`\mathsf{List}[u](e)` gives, and the
empty list with no argument. A receiver with a subscript or a transfer is
located first, with its indices and their effects. Any other receiver is
not used. The receiver is left as it is.
:::

:::readable MojoGrimoire.Interp.listCall
*Definition: a call of a list method.* A call of a method of a list reads
its arguments, ends the places the call ends, runs the method, releases
what the call made, and last destroys the values that its arguments
made.
:::

```pins
MojoGrimoire.Interp.listCall 1387111056639459523

MojoGrimoire.Interp.elementsEqual 11050150770565040752

MojoGrimoire.Interp.listMethodRun 4766200293002402928

MojoGrimoire.Interp.listArgs 4597433513149076447

MojoGrimoire.Interp.newLength 8353490624480000493

MojoGrimoire.Interp.resizeArg 14107509334017205927

MojoGrimoire.Interp.listInit 4931258290452134513

MojoGrimoire.Interp.compareFields 18117522992701372261
```
