import VersoManual
import MojoGrimoire.Check.Constructed
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Building an assigned value in place" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.checkStringDestination (pin := MojoGrimoire.Check.wholeOrigin) (pin := MojoGrimoire.Check.placeShapes) (pin := MojoGrimoire.Check.refShapes) (pin := MojoGrimoire.Check.shapesOverlap)
When a String sum is built into a place borrowed by the right operand,
the left operand must overlap that place. Thus `s = s + s` doubles
the text, while `s = t + s` for two distinct variables gives
`argumentExclusivity`. An explicit copy has its own storage.

Compare the shapes of the places, following references to their
origins. Different fields of one struct have different shapes. Two
elements of the same list or array have the same shape, even at
different indices. A reference returned with an entire struct as its
origin overlaps its fields, but its shape differs from theirs. On
the left such an origin overlaps a destination in the struct. On the
right it does not name the destination itself. A place below such a
reference has the shape of the whole origin, followed by the elements
of lists below it (`wholeOrigin`), so `s.ts[0] = s.wts()[1] + s.ts[0]`,
where `wts` returns `ref [self] List[String]`, fails.
:::

:::readable MojoGrimoire.Check.checkConstructed MojoGrimoire.Check.borrowingArgs (pin := MojoGrimoire.Check.changedArgs) (pin := MojoGrimoire.Check.consumedArgs) (pin := MojoGrimoire.Check.consumedReceiver)
An assignment `p = e` can construct its result directly in `p`. The
assignment fails with `argumentExclusivity` if an argument may change
a list containing `p`, or if the operation borrows, even immutably, such
a list or an element of a list held by `p`. Changing a list invalidates
references into its elements (`invalidates`). Places reached through
references take the shapes of what they point to (`placeShapes`), and a
call's result those of its origin arguments (`refShapes`). Here a
reference that a call returned stands for its whole origin: $`\ast_r`
and the fields and elements of arrays after it are left out
(`wholeOrigin`). So with `wv` and `wvs` returning `ref [self]`,
`s.ws[0] = s.wv().z.copy()` fails, as the copy borrows all of `s`, while
`s.wvs()[0] = s.b.copy()` builds into an element of a list that `s.b`
does not hold. An explicit copy `q.copy()` builds its result in `p` and
borrows `q`. A String sum whose left operand has the shapes of `p`
appends to `p` and borrows nothing against it, so
`s.ts[0] = s.ts[1] + s.wt()` is accepted while `s.ts[0] = s.wt() + s.ts[1]`
fails.

A function or method returning a reference or a value passed by
value (`byValueIn`) needs no such destination, except that a generic
result, such as a list method's element, is built in place. A struct
initializer and `List[u](e)` also build in place. The latter passes
`e` by `ref`, and so does `q.__init__(e)` on a list `q`, whose receiver
is no operand of it (`builtOperands`). A `mut` argument can change a
list held by the argument. A call through a thin
function value uses its function type to determine the result and which
arguments may change, consume or borrow a list. The callee itself is passed by value.

A reference returned by an inner call counts for each possible origin
(`changedArgs`, `originPlaces`). Suppose `pick` takes both arguments by `ref`
and may return a reference into either one. In a function with
`mut xss` and `ys`, the assignment `xss[0] = List[Int](pick(xss, ys))`
fails with `argumentExclusivity`, as the reference borrows `xss`. So
does `xss[0] = mk(pick(xss, ys))` for a function
`mk(ref x: List[Int]) -> List[Int]`, even if a local `ref` binding
holds the reference before the call. Likewise `hs[0] = takeList(hs)`
fails when `takeList` takes the list by `read`. The reference cannot be
passed to a `mut` parameter either.

A call that builds its result in `p` also changes what it takes by
value: each place `q` whose `q^` is passed to a `var` or `deinit`
parameter (`consumedArgs`), and a receiver `q^` whose `self` is `var`
or `deinit` (`consumedReceiver`). So `cs[0] = take(cs^)` fails with
`argumentExclusivity` on `cs`, and `h.cs[0] = h^.done()` fails on `h`
when `self` is `deinit`. An operator calls a method, so the same holds
for its operands. A `^` that a borrowing parameter or `self` receives
moves nothing, but borrows the place, so `cs[0] = look(cs^)` fails too.
There is no conflict when no result is built in `p`,
as for the inner call of `cs[0] = wrap(take(cs^))`.

The implicit move constructor in `p = q^` also builds its result in
`p`. It takes `q` mutably. After the target and value type checks,
`argumentExclusivity` on `q` precedes any flow error when `p` lies
inside an element of a list that `q` holds. This includes a target
reached through a reference. Moving a field into a sibling field
leaves the two places disjoint.
:::

```pins
MojoGrimoire.Check.checkStringDestination 17848969031760584241

MojoGrimoire.Check.placeShapes 15821696981922980376

MojoGrimoire.Check.refShapes 17617246697659978020

MojoGrimoire.Check.shapesOverlap 16177482885940651296

MojoGrimoire.Check.checkConstructed 13585031171828920209

MojoGrimoire.Check.borrowingArgs 16802487091755579682

MojoGrimoire.Check.changedArgs 11474144562223063670

MojoGrimoire.Check.consumedArgs 9417830777206749430

MojoGrimoire.Check.consumedReceiver 17144924994766742651

MojoGrimoire.Check.wholeOrigin 18101323711107388607
```
