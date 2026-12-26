import VersoManual
import MojoGrimoire.Parse.ListSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Lists written in the language" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.filledSource MojoGrimoire.Parse.reservedSource MojoGrimoire.Parse.unsetSource
*Rule: the constructors by keyword.* `List[T](length=n, fill=v)` is an empty
list resized to `n` copies of `v`, which it borrows, with room for exactly
`n`. `List[T](capacity=n)` is an empty list with room for `n`
elements. `List[T](unsafe_uninit_length=n)` is an empty list that `resize` gives the length `n`
and elements without a value. `List[T](move=xs^)` is the list `xs`, and moves no element.
:::

:::readable MojoGrimoire.Parse.filledArraySource
*Rule: an array of one value.* `Array[T, n](fill=v)` holds `n` copies of
`v`, which it borrows. Each copy is made where it stays.
:::

:::readable MojoGrimoire.Parse.listOfSource
*Definition: the list of what a loop gives.* It holds a copy of each element that a
loop over the value gives, in that order.
:::

:::readable MojoGrimoire.Parse.castIndexSource
*Rule: converting a list of indices.* `i.cast[t]()` is the list of the same length whose
numbers are of the type $`t`, each converted as it is stored.
:::

:::readable MojoGrimoire.Parse.tupleReversedSource MojoGrimoire.Parse.tupleJoinedSource MojoGrimoire.Parse.optionalMappedSource MojoGrimoire.Parse.optionalKeptSource
*Definition: values made of others.* The functions behind `t.reverse()`, `t.concat(u)` and `o.map(f)`.
The first two are written for the number of the elements, each of which moves out of its tuple.
The value that $`o` holds moves once, into the parameter of $`f`. When $`f` gives nothing, the result holds `None` as
a value, so `Bool(o.map(f))` is still `True` for an $`o` that is not empty. Two more
hold a value that tests true, or one that tests false, for `x or o` and `x and o`.
:::

:::readable MojoGrimoire.Parse.madeArraySource
*Definition: an array of default values in generic code.* Where $`n` is a
parameter, `Array[T, n]()` is checked as a function that makes as many values
`T()`. No such function runs: each instance of the generic code knows $`n`.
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

:::readable MojoGrimoire.Parse.compared MojoGrimoire.Parse.equalSource MojoGrimoire.Parse.equalArraySource
*Rule: equality.* `xs == ys` of two lists asks nothing of the elements when both
are the same elements in memory: a list equals itself, also one that holds a
value that is no number. Otherwise the lengths have to be the same, and then
the elements are compared in order by `!=`, up to the first two that differ. Two
arrays are always compared by their elements. `xs != ys` is no `xs == ys`.
:::

:::readable MojoGrimoire.Parse.beforeArraySource
*Rule: the order of arrays.* At each position in turn `x < y` is asked, and then
`y < x`. The first of these that holds decides which array comes first. When
none holds, `<=` and `>=` hold, and `<` and `>` do not.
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

:::readable MojoGrimoire.Parse.heldVars MojoGrimoire.Parse.heldTexts MojoGrimoire.Parse.eachClosureSource
*Rule: `deinit_with` of a closure.* The closure is borrowed for the whole call. Each
call of it also gets the variables that it refers to, by their names, and those that it
captures `mut` may change.
:::

:::readable MojoGrimoire.Parse.walkedSource
*Rule: a list of a dictionary, a set or an optional value.* `List(xs)` borrows `xs`. A loop over
it copies each key or element, and each copy moves three times on its way into the list. An `Optional`
gives its value to two iterators in turn, each with a copy that moves twice: the first only says how
many elements there are. The value that the second gives moves five times.
:::

:::readable MojoGrimoire.Parse.searchSource
*Rule: `binary_search_by`.* `s.binary_search_by(f)` of a view gives the index of an element for
which $`f` gives 0, or no value. The answers of $`f` have to be negative for the elements before it
and positive for those after it. Which elements $`f` is asked about depends only on their number and on which
answers are negative: the search never stops early, and an answer of 0 counts as one that is not
negative. Of $`n > 1` elements it asks about the one at $`\lfloor n/2 \rfloor - 1`, and then goes on
with $`n - \lfloor n/2 \rfloor` elements, the last ones after a negative answer and the first ones
otherwise. The one that is left is asked about again. An empty view asks nothing.
:::

:::readable MojoGrimoire.Parse.listSource
*Definition: the texts by name.* Each of these functions on lists has one
declaration for each type of the elements. That of `try_index` also depends
on how many bounds the call gives.
:::

```pins
MojoGrimoire.Parse.walkedSource 7989203684630108167

MojoGrimoire.Parse.listSource 11528086006108532848

MojoGrimoire.Parse.filledSource 4462184482140493363

MojoGrimoire.Parse.reservedSource 10970092798490777960

MojoGrimoire.Parse.filledArraySource 5944578590625623607

MojoGrimoire.Parse.sumSource 13337703415848216694

MojoGrimoire.Parse.addSource 3947978446741562337

MojoGrimoire.Parse.repeating 15680590332327628843

MojoGrimoire.Parse.productSource 1421330913832735397

MojoGrimoire.Parse.repeatSource 2596425042945721333

MojoGrimoire.Parse.findSource 2410824155812231024

MojoGrimoire.Parse.eachSource 4833745432519421357

MojoGrimoire.Parse.madeArraySource 7216008883491795324

MojoGrimoire.Parse.compared 16338369064656323977

MojoGrimoire.Parse.equalSource 6583480611510640073

MojoGrimoire.Parse.equalArraySource 1108633205900802164

MojoGrimoire.Parse.beforeArraySource 476395000091084949

MojoGrimoire.Parse.eachArraySource 9144066122352534297

MojoGrimoire.Parse.builtArraySource 10873192532494741048

MojoGrimoire.Parse.heldVars 1174241702216901015

MojoGrimoire.Parse.eachClosureSource 14774195890368115093

MojoGrimoire.Parse.unsetSource 6981642513178034411
MojoGrimoire.Parse.listOfSource 11192425758779111139

MojoGrimoire.Parse.castIndexSource 4877783608328959615

MojoGrimoire.Parse.tupleReversedSource 15544469263026687162

MojoGrimoire.Parse.tupleJoinedSource 17812268580658831543

MojoGrimoire.Parse.optionalMappedSource 2926482679556627159

MojoGrimoire.Parse.optionalKeptSource 9106943377081316784

MojoGrimoire.Parse.heldTexts 5003550842723286581

MojoGrimoire.Parse.searchSource 2516480465086764947
```
