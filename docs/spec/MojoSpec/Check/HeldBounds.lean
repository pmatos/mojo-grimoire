import VersoManual
import MojoGrimoire.Check.HeldBounds
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.HeldBounds` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Methods that need a bound of what a type holds: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.heldTypes
*Definition: the values in a value.* A value of a library type holds values of
the types in its brackets, and where one of these is a library type too, those
that it holds.
:::

:::readable MojoGrimoire.Check.lacksForMethod MojoGrimoire.Check.unprovenMethod MojoGrimoire.Check.constraintError
*Rule: a constraint that is broken or not proved.* `v.copy()` needs values that can be
copied, and `v == w` and `v != w` values that can be compared, which for a dictionary or
a set must be copyable too. A search, `x in v`, `v.count(x)` or `v.index(x)`, compares as well. When a type that is no type parameter lacks this, the
call is a `violatedConstraint`, or a `notCopyable` where the type has no such method. When only type parameters lack
it, their bounds do not prove what the call needs, which is an `unprovenConstraint`. So in
`def f[T: Movable & Deinitable](v: Variant[Int, T])` the call `v.copy()` is unproven, and
with a type that cannot be copied in place of `Int` it is violated.
:::

:::readable MojoGrimoire.Check.isOpenedName MojoGrimoire.Check.askedTrait? MojoGrimoire.Check.lacksEvidence
*Rule: methods that ask for more than the bounds.* Every list has the method `pop`, but it moves
an element. So where the elements have the type of a type parameter `T`, the bounds of `T` must
include `Movable`, or `xs.pop()` is an `unprovenConstraint`. These methods ask for a trait:

- `Movable`: `pop`, `reverse`, `reserve` and `swap_elements` of a list, `take` of an optional value;
- `Deinitable`: `clear` of a list, a dictionary, a set, a deque and a linked list, `shrink` of a list,
  and `set` of a variant;
- `Copyable`: `copy` of each of these and of an array and a counter, and `values` of a dictionary.

In `def f(xs: List)` the type of the elements is open, and nothing is known of it, so all of these
calls are unproven:
```
def f(mut xs: List):
    print(len(xs))  # allowed
    _ = xs.pop()    # error

def g[T: Movable](mut xs: List[T]):
    _ = xs.pop()    # allowed
```
:::

```pins
MojoGrimoire.Check.heldTypes 9482857521671022808

MojoGrimoire.Check.lacksForMethod 6185495149549474970

MojoGrimoire.Check.unprovenMethod 2143427453093453802

MojoGrimoire.Check.constraintError 7558823871417594843

MojoGrimoire.Check.isOpenedName 9614055623188804342

MojoGrimoire.Check.askedTrait? 11546414558087198200

MojoGrimoire.Check.lacksEvidence 2295886600319544162
```
