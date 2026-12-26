import VersoManual
import MojoGrimoire.Parse.AtomicSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Atomic values" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.atomicSource MojoGrimoire.Parse.atomicDecl
*Definition: the type `Atomic[T]`.* It is a struct with one field, which
`Atomic[T](v)` fills with $`v`. It moves and does not copy, whatever $`T` is,
and its value dies with it. The program cannot name the field.
:::

:::readable MojoGrimoire.Parse.atomicNumberSource MojoGrimoire.Parse.sameBits
*Rule: the operations on a number.*

- `a.load()` gives the value, and `a.store(v)` sets it to $`v`.
- `a.fetch_add(v)` and `a.fetch_sub(v)` add to the value or subtract from it,
  as `+` and `-` of $`T` do, and give the value from before. `a += v` and
  `a -= v` do the same and give nothing.
- `a.max(v)` keeps the greater of the value and $`v`, and `a.min(v)` the
  lesser. A NaN loses against a number, and of two equal numbers $`v` stays,
  which shows for zeros.
- `a.compare_exchange(e, d)` sets the value to $`d` and gives `True` when the
  value is $`e`. Otherwise it sets the place $`e` to the value and gives
  `False`. It compares two floating-point numbers by their bits: a NaN is
  equal to itself, and `0.0` is not `-0.0`.

All but `load` change `a`, so `a` must be a place that can change. Each
method has another form in the library, on a pointer to a number. Therefore a
call with an argument that does not fit is `noMatchingMethod`, as for any
method with several declarations.
:::

:::readable MojoGrimoire.Parse.orderVariable MojoGrimoire.Parse.failureVariable MojoGrimoire.Parse.withOrderings
*Rule: an operation with an ordering.* `a.load[ordering=Ordering.acquire]()` does
what `a.load()` does, and so for the other operations of an `Atomic`, also on a pointer:
`Atomic[T].load[ordering=Ordering.acquire](p)`. The
ordering says what other threads may conclude from the operation, not what it
gives.

`a.compare_exchange[success_ordering=x, failure_ordering=y](e, d)` has the ordering $`x` if it
exchanges the values, and otherwise $`y`.
:::

:::readable MojoGrimoire.Parse.atomicPointedSource
*Rule: the operations on a pointer.* `Atomic[T].load(p)`,
`Atomic[T].store(p, v)`, and the same for `fetch_add`, `max`, `min` and
`compare_exchange`, do to the number behind the pointer $`p` what the method
does to the value of an `Atomic`. The number need not be in an `Atomic`: it may
be any variable or element of the type $`T`. There is no such form of
`fetch_sub`.

- The target of $`p` must have exactly the type $`T`, and each operation but
  `load` needs a pointer that may change it. Another argument is
  `noMatchingInit`.
- `Atomic[T].load(a)` with an `Atomic` $`a` is `a.load()`, and so for the
  others.

Each of them is a use of $`p`, so the target lives until then.
:::

:::readable MojoGrimoire.Parse.atomicOtherSource
*Rule: the operations on another value.* When $`T` is no type of numbers, no
call of these methods fits: each is `noMatchingMethod`.
:::

```pins
MojoGrimoire.Parse.atomicSource 484701310430377172

MojoGrimoire.Parse.atomicDecl 5997070177666451009

MojoGrimoire.Parse.atomicNumberSource 6869764774377936512

MojoGrimoire.Parse.sameBits 13783494349694405547

MojoGrimoire.Parse.atomicOtherSource 13871340374475412789

MojoGrimoire.Parse.atomicPointedSource 12862020414226665416

MojoGrimoire.Parse.orderVariable 18424372867246562041

MojoGrimoire.Parse.failureVariable 10253960629686931785

MojoGrimoire.Parse.withOrderings 5375260241163501677
```
