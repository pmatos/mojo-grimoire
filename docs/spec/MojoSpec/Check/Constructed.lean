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
for its operands, and a list literal takes each element so: `x.ys[0] = [x^]` fails. A `^` that a borrowing parameter or `self` receives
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

:::readable MojoGrimoire.Check.givesView MojoGrimoire.Check.writtenArgs MojoGrimoire.Check.operandShapes
*Rule: a view as an operand.* A view that is passed borrows what it shows, although it is
itself passed by value. So `s = String(s.strip())` fails with `argumentExclusivity`: the call
builds the new text in `s` while it reads the old one. The same holds for a view of a list,
as in `xs = List(xs[1:])`. A view in a call inside an argument is no operand of the outer
call: `s = String(String(s.strip()))` is accepted.
:::

:::readable MojoGrimoire.Check.wholeArgs MojoGrimoire.Check.callCanRaise
*Exceptions.* The result is built elsewhere, and then moved to `p`, in two cases. In one, the
call can raise, since `p` keeps its value when it does. In the other, `p` as a whole, or what
holds it, is an argument to read, as in `s = f(s, s.strip())`. An operation on a text takes
only its first operand so and the others as views: `s = s + s.strip()` is accepted and
`s = s.strip() + s` is not.
:::

:::readable MojoGrimoire.Check.textOperands
*Operands that are views.* An operation on a text takes each text after the first
as a view, so `t = s.replace(" ", t)` fails: the result is built in `t` while the
operation reads it. `ascii` takes only a view, and `format` its arguments as they are.
:::

```pins
MojoGrimoire.Check.checkStringDestination 18066512653907774625

MojoGrimoire.Check.placeShapes 6338167760496725505

MojoGrimoire.Check.refShapes 15359694170865038692

MojoGrimoire.Check.shapesOverlap 7776769054144881637

MojoGrimoire.Check.checkConstructed 17858925873271702411

MojoGrimoire.Check.borrowingArgs 3749414395298291138

MojoGrimoire.Check.changedArgs 15824785929801419051

MojoGrimoire.Check.consumedArgs 8755673300956428532

MojoGrimoire.Check.consumedReceiver 11345334166942879245

MojoGrimoire.Check.wholeOrigin 2433083551232660984

MojoGrimoire.Check.givesView 53784125127073007

MojoGrimoire.Check.writtenArgs 6514691763773392319

MojoGrimoire.Check.operandShapes 1583414333155282070

MojoGrimoire.Check.wholeArgs 1771511371809708570

MojoGrimoire.Check.callCanRaise 7850508279535169110

MojoGrimoire.Check.textOperands 16261168224041108233
```
