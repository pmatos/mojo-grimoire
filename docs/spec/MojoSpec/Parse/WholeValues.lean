import VersoManual
import MojoGrimoire.Parse.WholeValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Transfers of whole values" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.wholeValue?
*Rule: a value needs no transfer.* The value of a call that returns no reference
is in a temporary that nothing else names, so `f(e^*)^` is `f(e^*)`. A
subscript `s[i]` is such a call when the struct of $`s` has a `__getitem__` that
returns a value, and no `__setitem__`. A conditional expression is no such call, and
neither is a tuple of places.
:::

:::readable MojoGrimoire.Parse.movedValue MojoGrimoire.Parse.movedLines?
*Rule: a variable given by a transfer.* `var x = f(e^*)` builds the value in
$`x`. `var x = f(e^*)^` makes a temporary first and moves it into $`x`, and so does
an assignment to a place, also to an element of a list. `var _ = f(e^*)^` moves
nothing. An assignment through a
`__setitem__` passes the value to that method, with no move of its own.
:::

```pins

MojoGrimoire.Parse.TyEnv.wholeValue? 2259468256450652754

MojoGrimoire.Parse.movedValue 14708054743219392446

MojoGrimoire.Parse.movedLines? 10847024638947074459
```
