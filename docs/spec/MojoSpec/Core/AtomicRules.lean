import VersoManual
import MojoGrimoire.Core.AtomicRules
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Orderings and scopes of atomic values" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.orderings
*Definition: orderings.* An operation on an atomic value can name one of five
orderings: `relaxed`, `acquire`, `release`, `acquire_release` and `sequential`,
which is the default.
:::

:::readable MojoGrimoire.Core.orderingMark
*Definition: computed orderings.* An ordering that is computed is marked until its number is
known.
:::

:::readable MojoGrimoire.Core.refusesOrdering
*Rule: orderings that an operation does not take.* A `load` has nothing to release, so it
takes neither `release` nor `acquire_release`. A `store` has nothing to acquire, so it takes
neither `acquire` nor `acquire_release`.
:::

:::readable MojoGrimoire.Core.scopeStart MojoGrimoire.Core.isAtomicScope
*Definition: scopes.* `Atomic[T, scope="x"]` says which threads the operations are for. It
changes no result, but two types with different scopes are different types. The empty text is
the default. A text without the name `scope` is an argument too many.
:::

```pins
MojoGrimoire.Core.orderingMark 12756906899206004182

MojoGrimoire.Core.refusesOrdering 3251082486394686179

MojoGrimoire.Core.scopeStart 2159528577232901507

MojoGrimoire.Core.isAtomicScope 4947135712826006926

MojoGrimoire.Core.orderings 18274635318381213109
```
