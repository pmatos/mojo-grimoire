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

:::readable MojoGrimoire.Check.heldTypes MojoGrimoire.Check.declaredParts
*Definition: the values in a value.* A value of a library type holds values of
the types in its brackets, and where one of these is a library type too, those
that it holds. What they are is known once each of these types is declared.
:::

:::readable MojoGrimoire.Check.namesOneOf
*Definition: naming a trait.* A struct names a trait of the library when its list has the trait, or a trait of the
program whose own list names it.
:::

:::readable MojoGrimoire.Check.lacksForMethod MojoGrimoire.Check.unprovenMethod MojoGrimoire.Check.placeOfParameter MojoGrimoire.Check.constraintError
*Rule: a constraint that is broken or not proved.* `v.copy()` needs values that can be
copied, and `v == w` and `v != w` values that can be compared, which for a dictionary or
a set must be copyable too. Where a set leaves the type of its elements open, as in `def f(s: Set)`, nothing
proves that they are copied, so `s == s` and `s <= s` are unproven. A search, `x in v`, `v.count(x)` or `v.index(x)`, compares as well.
A method that may destroy an entry, such as `d[k] = w`, `|` or `pop`, needs keys and
values that are `Deinitable`, and so does one of a set that may destroy an element. When a type that is no type parameter lacks this, the
call is a `violatedConstraint`, or a `notCopyable` where the type has no such method. When only type parameters lack
it, their bounds do not prove what the call needs, which is an `unprovenConstraint`. So in
`def f[T: Movable & Deinitable](v: Variant[Int, T])` the call `v.copy()` is unproven, and
with a type that cannot be copied in place of `Int` it is violated. The bounds of a type parameter `T` never say
enough for the methods of `MaybeUninit[T]` that need more of it, so these are unproven.
:::

:::readable MojoGrimoire.Check.operatorError
*Rule: comparing optional values.* `==` of two optional values has several declarations, so
where the held type cannot be compared none fits, `noMatchingMethod`. When only type parameters lack
equality, the comparison is an `unprovenConstraint`.
:::

:::readable MojoGrimoire.Check.isBareKey
*Rule: the bare `Counter` cannot be destroyed.* In `def f(var c: Counter)`, and with `Counter[...]`, nothing says that $`c` is
`Deinitable`, so a call must end it, and `c.copy()`, `c + c` and the like, which make another counter, are an `unprovenConstraint`.
With `Counter[_]` it can be destroyed and copied, as with every `Counter[K]`.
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
MojoGrimoire.Check.namesOneOf 9690019290044825619

MojoGrimoire.Check.heldTypes 9482857521671022808

MojoGrimoire.Check.lacksForMethod 5364240871605347441

MojoGrimoire.Check.declaredParts 13863544023163269247

MojoGrimoire.Check.unprovenMethod 2143427453093453802

MojoGrimoire.Check.constraintError 1613057739354056627

MojoGrimoire.Check.isOpenedName 9614055623188804342

MojoGrimoire.Check.askedTrait? 11546414558087198200

MojoGrimoire.Check.lacksEvidence 176729623318886842

MojoGrimoire.Check.operatorError 8985394853959376100

MojoGrimoire.Check.placeOfParameter 3652422545734817333

MojoGrimoire.Check.isBareKey 5417007643514238278
```
