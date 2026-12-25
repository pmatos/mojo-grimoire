import VersoManual
import MojoGrimoire.Check.SharedOrigin
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Parameters with an origin of their own" =>

:::moduleDocs
:::

The function

```
def total[o: Origin](ref [o] a: List[Int], ref [o] b: List[Int]) -> Int:
```

takes two references with one origin. A call must pass places that agree with
that, although nothing else in the call depends on it.

:::readable MojoGrimoire.Check.sharedPlaces
*Definition: the places of a written origin.* The first argument with the
origin $`o` says what $`o` is: the place that is passed, or what the pointer
that is passed points to. In `ref a: S, ref [a.x] b: T` the origin of `b` is
the field `x` of the place passed for `a`. A parameter `a` that is not passed
`ref` gives no place, so nothing can be passed for `b`.
:::

:::readable MojoGrimoire.Check.sharedLocs
*Rule: arguments outside a written origin.* Each later argument with the origin
must be one of these places, or a field in one of them. A pointer must point
to such places only. Otherwise the call is `typeMismatch`. The element of a
list is not in the list: with `ref a: List[T], ref [a] b: T`, the call
`f(xs, xs[0])` is `typeMismatch`, and `ref [a[0]] b: T` takes the element. When the call names the
origin of the struct, `V[origin_of(x)].m(y)`, a parameter `ref [Self.o] b` takes only `x` or a field of it.
:::

:::readable MojoGrimoire.Check.boundFit
*Rule: a place that must be changeable.* A parameter `ref [o] a: T` with
`[o: MutOrigin]` takes only a place that the caller may change. For any other
place the call is `typeMismatch`, where a parameter `mut a: T` gives
`immutablePlace`. The parameter of a type that is used by value, such as
$`\mathsf{Int}`, gives the same error as `mut` does.
:::

```pins
MojoGrimoire.Check.sharedPlaces 11694803498671531539

MojoGrimoire.Check.sharedLocs 11339935346326844751

MojoGrimoire.Check.boundFit 520779683343939486
```
