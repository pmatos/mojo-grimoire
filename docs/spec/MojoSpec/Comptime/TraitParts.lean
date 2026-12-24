import VersoManual
import MojoGrimoire.Comptime.TraitParts
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Traits of types that hold values: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.namedTraits MojoGrimoire.Comptime.traitParts
*Rule: traits that the parts give.* A list, an array, a tuple or an `Optional`
is copied, compared, hashed and written when the values in it are. Some traits
it has whatever it holds: each of them can be moved, a list has a length and can
be empty, and an `Optional` can be iterated over. So `conforms_to(List[T], Copyable)` is the
same question as `conforms_to(T, Copyable)`. A tuple has such a trait when all
its elements do. A tuple or an `Optional` is also `RegisterPassable` when each
type that it holds is, but never `TrivialRegisterPassable`. `KeyElement` is a short name for `Copyable`, `Hashable` and
`Equatable` together.
:::

```pins

MojoGrimoire.Comptime.namedTraits 11391035324238816064

MojoGrimoire.Comptime.traitParts 17178804472414006074
```
