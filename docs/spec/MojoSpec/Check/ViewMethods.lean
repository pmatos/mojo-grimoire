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

:::readable MojoGrimoire.Check.viewConv MojoGrimoire.Check.takesView MojoGrimoire.Check.joinedParam
*Definition: a view as an argument.* A view that can change its elements
counts as an access that changes them, whatever the callee does, unless the
type of the parameter says `mut=False`. Any other view counts as an access
that reads them. So two arguments of a call may not show elements of the
same list when one of them is a view that can change it. The list given to the `join` of a `String` counts as such a view.
:::

:::readable MojoGrimoire.Check.viewMisfit MojoGrimoire.Check.receiverMisfit
*Definition: a view that cannot change its elements.* It has not the type of
a parameter that says `mut=True`. It is no receiver of `reverse`,
`copy_from` or `swap_elements` either, which is a type mismatch. `reverse`
needs elements of a number type.
:::

:::readable MojoGrimoire.Check.viewMethodName MojoGrimoire.Check.changesView MojoGrimoire.Check.searchesView MojoGrimoire.Check.viewMethod
*Definition: the methods of a view.* A view takes a contiguous slice and no
strided one. It has the methods `__len__`, `__bool__`, `__getitem__`,
`unsafe_get` and `copy`, and these:

- `__eq__`, `__ne__` and `__contains__`, for elements that are `Equatable`.
  The other operand of a comparison is a view or a list, and the two may
  show the same elements.
- `fill`, `reverse`, `copy_from`, `swap_elements` and `unsafe_swap_elements`, which change the
  elements and not the view, so they take it `read`.
- `as_imm`, `unsafe_subspan`, `binary_search_by` and `__reversed__`, which other operations give
  (`MojoGrimoire.Parse.TyEnv.viewMethodCall`).
- The two steps of `sort`, which move and exchange elements, for a view that
  can change them.

It has no method that changes a length, such as `append`. The view
`Span(a)` of a view `a` only reads its elements.
:::

```pins
MojoGrimoire.Check.viewConv 6611787287945760943

MojoGrimoire.Check.viewMisfit 9317304264886680120

MojoGrimoire.Check.receiverMisfit 4241413115663144975

MojoGrimoire.Check.viewMethodName 6722917736617780228

MojoGrimoire.Check.changesView 6648325456830133235

MojoGrimoire.Check.searchesView 4261180911739914284

MojoGrimoire.Check.viewMethod 9642266988339064293

MojoGrimoire.Check.takesView 11679783495265564172

MojoGrimoire.Check.joinedParam 15992289648851829544
```
