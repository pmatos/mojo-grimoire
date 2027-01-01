import VersoManual
import MojoGrimoire.Parse.TrivialFlags
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Trivial copies, moves and destructions" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.triviallyFlag
*Definition: trivial copies, moves and destructions.* Each of the three is trivial
for a number, a `Bool`, `None`, a literal of a text, a pointer and a view, whether or not its type names the origin. An `Atomic` has a trivial move and
destruction, and no copy. A `String`, a list and an `Error` have a trivial move
only. For an array it is trivial when it is for the elements, and for a struct when it is for
every field, unless the struct declares its own copy initializer, move initializer or
`__deinit__`. So with

```
struct S(Copyable):
    var name: String
```

`S.__unsafe_is_trivially_movable` is `True` and `S.__unsafe_is_trivially_copyable` is
`False`.
:::

```pins
MojoGrimoire.Parse.triviallyFlag 15380107073405883052
```
