import VersoManual
import MojoGrimoire.Check.Constructed
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Building an assigned value in place" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.checkConstructed MojoGrimoire.Check.borrowingArgs
An assignment `p = e` can construct its result directly in `p`. The
assignment fails with `argumentExclusivity` if an argument may change
a list containing `p`, or if the operation borrows an element of a
list held by `p`. Changing a list invalidates references into its
elements (`invalidates`).

A function or method returning a reference or a value passed by
value (`byValueIn`) needs no such destination, except that a generic
result, such as a list method's element, is built in place. A struct
initializer and `List[u](e)` also build in place. The latter passes
`e` by `ref`. Both a `mut` argument and a possibly mutable `ref`
argument can change a list held by the argument. A call through a thin
function value uses its function type to determine the result and which
arguments may change or borrow a list. The callee itself is passed by value.

The implicit move constructor in `p = q^` also builds its result in
`p`. It takes `q` mutably. After the target and value type checks,
`argumentExclusivity` on `q` precedes any flow error when `p` lies
inside an element of a list that `q` holds. This includes a target
reached through a reference. Moving a field into a sibling field
leaves the two places disjoint.
:::

```pins
MojoGrimoire.Check.checkConstructed 13898568364031760552

MojoGrimoire.Check.borrowingArgs 16802487091755579682
```
