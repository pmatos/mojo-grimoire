import VersoManual
import MojoGrimoire.Parse.ListSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Lists written in the language" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.filledSource MojoGrimoire.Parse.reservedSource MojoGrimoire.Parse.movedSource
*Rule: the constructors by keyword.* `List[T](length=n, fill=v)` is an empty
list resized to `n` copies of `v`, which it borrows, with room for exactly
`n`. `List[T](capacity=n)` is an empty list with room for `n`
elements. `List[T](move=xs^)` is the list `xs`, and moves no element.
:::

:::readable MojoGrimoire.Parse.filledArraySource
*Rule: an array of one value.* `Array[T, n](fill=v)` holds `n` copies of
`v`, which it borrows. Each copy is made where it stays.
:::

:::readable MojoGrimoire.Parse.builtArraySource
*Rule: an array of built elements.* `Array[T, n]()` holds `n` values `T()`, and
`Array[T, n](fill_with=f)` the values `f(0)`, `f(1)` and so on, in that order. Each is
built where it stays, so none moves.
:::

:::readable MojoGrimoire.Parse.sumSource MojoGrimoire.Parse.addSource
*Rule: `+` and `+=`.* `xs + ys` copies `xs`, then moves the elements of
`ys` to the end of the copy. It takes `ys`, so a plain variable there is
an implicit copy. `xs += ys` moves the elements of `ys` to the end of `xs`.
:::

:::readable MojoGrimoire.Parse.repeating MojoGrimoire.Parse.productSource MojoGrimoire.Parse.repeatSource
*Rule: `*` and `*=`.* `xs *= n` empties the list for $`n \le 0`. Otherwise
it holds a copy of the list aside, makes room for all the elements, and
copies those of the held list to the end $`n - 1` times. The held list then
dies. `xs * n` is a new empty list for $`n \le 0`, and otherwise a copy of
`xs` on which `*= n` ran.
:::

:::readable MojoGrimoire.Parse.findSource
*Rule: `try_index`.* `xs.try_index(v, start, stop)` searches as `index`
does. It gives the index as an `Optional[Int]`, which is empty where `index`
raises.
:::

:::readable MojoGrimoire.Parse.eachSource MojoGrimoire.Parse.eachArraySource
*Rule: `deinit_with`.* `xs^.deinit_with(f)` takes the list and calls `f`
with each element, the first one first. The element goes to `f` with no
move. When `f` borrows it, it is destroyed after the call, so its type must be
`Deinitable`. An array has the same method.
:::

:::readable MojoGrimoire.Parse.listSource
*Definition: the texts by name.* Each of these functions on lists has one
declaration for each type of the elements. That of `try_index` also depends
on how many bounds the call gives.
:::

```pins
MojoGrimoire.Parse.listSource 16772024917102559943

MojoGrimoire.Parse.filledSource 4462184482140493363

MojoGrimoire.Parse.reservedSource 10970092798490777960

MojoGrimoire.Parse.movedSource 5330606616700062760

MojoGrimoire.Parse.filledArraySource 5944578590625623607

MojoGrimoire.Parse.sumSource 13337703415848216694

MojoGrimoire.Parse.addSource 3947978446741562337

MojoGrimoire.Parse.repeating 15680590332327628843

MojoGrimoire.Parse.productSource 1421330913832735397

MojoGrimoire.Parse.repeatSource 2596425042945721333

MojoGrimoire.Parse.findSource 2410824155812231024

MojoGrimoire.Parse.eachSource 4833745432519421357

MojoGrimoire.Parse.eachArraySource 9144066122352534297

MojoGrimoire.Parse.builtArraySource 10873192532494741048
```
