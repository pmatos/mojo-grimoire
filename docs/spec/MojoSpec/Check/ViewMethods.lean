import VersoManual
import MojoGrimoire.Check.ViewMethods
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The methods of a view" =>

:::moduleDocs
:::

A view names consecutive elements of a list or an array. Its *origin* is
the place that holds them. A view can change its elements when the place
that it is taken from may change, and its type does not say `mut=False`.

:::readable MojoGrimoire.Check.viewConv
*Definition: a view as an argument.* A view that can change its elements
counts as an access that changes them, whatever the callee does, unless the
type of the parameter says `mut=False`. Any other view counts as an access
that reads them. So two arguments of a call may not show elements of the
same list when one of them is a view that can change it.
:::

:::readable MojoGrimoire.Check.viewMisfit MojoGrimoire.Check.receiverMisfit
*Definition: a view that cannot change its elements.* It has not the type of
a parameter that says `mut=True`. It is no receiver of `reverse`,
`copy_from` or `swap_elements` either, which is a type mismatch. `reverse`
needs elements of a number type.
:::

:::readable MojoGrimoire.Check.viewMethodName MojoGrimoire.Check.changesView MojoGrimoire.Check.searchesView MojoGrimoire.Check.viewMethod
*Definition: the methods of a view.* A view takes a contiguous slice and no
strided one. It has the methods `__len__`, `__bool__`, `__getitem__` and
`copy`, and these:

- `__eq__`, `__ne__` and `__contains__`, for elements that are `Equatable`.
  The other operand of a comparison is a view or a list, and the two may
  show the same elements.
- `fill`, `reverse`, `copy_from` and `swap_elements`, which change the
  elements and not the view, so they take it `read`.
- The two steps of `sort`, which move and exchange elements, for a view that
  can change them.

It has no method that changes a length, such as `append`. The view
`Span(a)` of a view `a` only reads its elements.
:::

:::readable MojoGrimoire.Check.viewConforms
*Rule: the traits of a view.* A `StringSpan` and a `Span` can be the argument for a type parameter with one of
these bounds. A `Span` has a length and a `StringSpan` has none, since a text has several. A `Span` can be
printed, compared or hashed when its elements can. No view has an order that `Comparable` asks for.
:::

```pins
MojoGrimoire.Check.viewConv 7472551718706765013

MojoGrimoire.Check.viewMisfit 9317304264886680120

MojoGrimoire.Check.receiverMisfit 4241413115663144975

MojoGrimoire.Check.viewMethodName 6722917736617780228

MojoGrimoire.Check.changesView 9447403350436129210

MojoGrimoire.Check.searchesView 4261180911739914284

MojoGrimoire.Check.viewMethod 6377464239292990305

MojoGrimoire.Check.viewConforms 1820814002300553337
```
