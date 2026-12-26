import VersoManual
import MojoGrimoire.Check.AnyOrigins
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types that name any origin" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.pointsAnywhere MojoGrimoire.Check.namesAny MojoGrimoire.Check.spellsAny
*Definition: types with a pointer to any origin.* A type names such a pointer when it is one, or a view, with the origin
`MutUnsafeAnyOrigin` or `ImmUnsafeAnyOrigin`, or when one of its arguments does, as in
`Dict[Int, Pointer[T, MutUnsafeAnyOrigin]]`. The type of a function that takes one names none.
:::

:::readable MojoGrimoire.Check.anyField MojoGrimoire.Check.checkFieldsBefore
*Rule: no field may point anywhere.* A field whose declared type names a pointer to any origin is
`invalidType`. The declaration of the struct is rejected at the place of the field among its
members: after the errors in the types that the program writes, after an error in the body of a function
or of a method above the field, and before one in a method below it. A field of the type `Self.T` may hold such a pointer when the
argument for `T` is one. So the first struct is rejected, and `Box[P]` is not:

```
comptime P = Pointer[Int, MutUnsafeAnyOrigin]

struct Held:
    var p: P

struct Box[T: Copyable & Movable & Deinitable]:
    var value: Self.T
```
:::

```pins

MojoGrimoire.Check.pointsAnywhere 4082196911096418863

MojoGrimoire.Check.namesAny 7363768868233455118

MojoGrimoire.Check.spellsAny 2983890457217731603

MojoGrimoire.Check.anyField 8131131567680137197

MojoGrimoire.Check.checkFieldsBefore 12210113278393474340
```
