import VersoManual
import MojoGrimoire.Parse.StaticTuples
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Making and asking static tuples" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.staticTuple? MojoGrimoire.Parse.emptyElement? MojoGrimoire.Parse.staticCreation?
*Rule: making a static tuple.* `StaticTuple[T, n](a, b, …)` takes $`n` values, each
expected to be a $`T`, or one value for every element, also as `fill=`. A value that does not
convert to $`T` leaves no matching initializer. `StaticTuple[T, n]()` leaves the elements
without a meaning, so a program may only read those that it has stored since. Here they are
zero, as those of `IndexList[n]()` are in the language. `Index(a, b, …)` is `IndexList[n](a, b, …)`
for as many indices as it has arguments.
:::

:::readable MojoGrimoire.Parse.memberPlace
*Rule: the number of elements.* `t.size` of a static tuple, `StaticTuple[T, n].size`
and `a.length` of an array are the number of elements, a constant. So is `b.size` of a `BitSet[n]`, which is $`n`,
and `Deque[T].default_capacity`, which is 64. The fields `_value` and `_count` of a `CountTuple[K]` are its key and its count.
:::

:::readable MojoGrimoire.Parse.staticCall?
*Rule: an index in brackets.* `t.get[i]()` is the element at the constant $`i`. If there is none,
that is an error of the instantiation, `violatedConstraint`. The methods of a `BitSet`, of a tuple and of an
optional value that make another one are in sections of their own.
:::

```pins

MojoGrimoire.Parse.staticTuple? 3969153964238226503

MojoGrimoire.Parse.emptyElement? 3220151143671746153

MojoGrimoire.Parse.staticCreation? 14560380720892822473

MojoGrimoire.Parse.memberPlace 14148504034970716752

MojoGrimoire.Parse.staticCall? 9054667029645165835
```
