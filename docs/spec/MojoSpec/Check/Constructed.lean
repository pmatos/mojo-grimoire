import VersoManual
import MojoGrimoire.Check.Constructed
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Building an assigned value in place" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.checkConstructed MojoGrimoire.Check.borrowingArgs (pin := MojoGrimoire.Check.changedArgs) (pin := MojoGrimoire.Check.possibleLocation) (pin := MojoGrimoire.Check.consumedArgs) (pin := MojoGrimoire.Check.consumedReceiver)
An assignment `p = e` can construct its result directly in `p`. The
assignment fails with `argumentExclusivity` if an argument may change
a list containing `p`, or if the operation borrows an element of a
list held by `p`. Changing a list invalidates references into its
elements (`invalidates`).

A function or method returning a reference or a value passed by
value (`byValueIn`) needs no such destination, except that a generic
result, such as a list method's element, is built in place. A struct
initializer and `List[u](e)` also build in place. The latter passes
`e` by `ref`, and so does `q.__init__(e)` on a list `q`, whose receiver
is no operand of it (`builtOperands`). Both a `mut` argument and a possibly mutable `ref`
argument can change a list held by the argument. A call through a thin
function value uses its function type to determine the result and which
arguments may change, consume or borrow a list. The callee itself is passed by value.

A possibly mutable reference returned by an inner call counts for
each possible origin (`changedArgs`, `possibleLocation`). Suppose
`pick` takes both arguments by `ref` and may return a reference into
either one. In a function with `mut xss` and `ref ys`, the assignment
`xss[0] = List[Int](pick(xss, ys))` fails with `argumentExclusivity`.
So does `xss[0] = mk(pick(xss, ys))` for a function
`mk(ref x: List[Int]) -> List[Int]`, even if a local `ref` binding
holds the reference before the call. Taking `ys` by `read` makes the
reference immutable, so both assignments are allowed. In neither
case can the reference be passed to a `mut` parameter.

A call that builds its result in `p` also changes what it takes by
value: each place `q` whose `q^` is passed to a `var` or `deinit`
parameter (`consumedArgs`), and a receiver `q^` whose `self` is `var`
or `deinit` (`consumedReceiver`). So `cs[0] = take(cs^)` fails with
`argumentExclusivity` on `cs`, and `h.cs[0] = h^.done()` fails on `h`
when `self` is `deinit`. An operator calls a method, so the same holds
for its operands. A `^` that a borrowing parameter or `self` receives
moves nothing. Nor is there a conflict when no result is built in `p`,
as for the inner call of `cs[0] = wrap(take(cs^))`.

The implicit move constructor in `p = q^` also builds its result in
`p`. It takes `q` mutably. After the target and value type checks,
`argumentExclusivity` on `q` precedes any flow error when `p` lies
inside an element of a list that `q` holds. This includes a target
reached through a reference. Moving a field into a sibling field
leaves the two places disjoint.
:::

```pins
MojoGrimoire.Check.checkConstructed 4459801837049428684

MojoGrimoire.Check.borrowingArgs 16802487091755579682

MojoGrimoire.Check.changedArgs 15604152099901296621

MojoGrimoire.Check.possibleLocation 11200906430888642128

MojoGrimoire.Check.consumedArgs 1371336616232723115

MojoGrimoire.Check.consumedReceiver 12024072982298620135
```
