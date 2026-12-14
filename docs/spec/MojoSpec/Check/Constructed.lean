import VersoManual
import MojoGrimoire.Check.Constructed
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Building an assigned value in place" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.checkConstructed MojoGrimoire.Check.borrowingArgs (pin := MojoGrimoire.Check.changedArgs) (pin := MojoGrimoire.Check.consumedArgs) (pin := MojoGrimoire.Check.consumedReceiver)
An assignment `p = e` can construct its result directly in `p`. The
assignment fails with `argumentExclusivity` if an argument may change
a list containing `p`, or if the operation borrows, even immutably, such
a list or an element of a list held by `p`. Changing a list invalidates
references into its elements (`invalidates`). Places reached through
references take the shapes of what they point to (`placeShapes`), and a
borrow or a destination that is a whole part of an origin that is not
named stands for the whole origin (`changeShape`).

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
(`changedArgs`, `locOf`). Suppose `pick` takes both arguments by `ref`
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
MojoGrimoire.Check.checkConstructed 15263678168374108282

MojoGrimoire.Check.borrowingArgs 16802487091755579682

MojoGrimoire.Check.changedArgs 1684168311236830501

MojoGrimoire.Check.consumedArgs 1371336616232723115

MojoGrimoire.Check.consumedReceiver 12024072982298620135
```
