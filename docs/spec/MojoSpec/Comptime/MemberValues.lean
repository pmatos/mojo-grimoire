import VersoManual
import MojoGrimoire.Comptime.MemberValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Members where the struct is known: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.heldMembers
*Rule: a parameter inferred through a member.* In a struct with the parameter
`Z` and `comptime E = Self.Z`, an argument of the type `Self.E` gives `Z` its
value when the struct is constructed without brackets.
:::

:::readable MojoGrimoire.Comptime.asPromised
*Rule: a literal for a member that is a value.* When a trait asks for
`comptime k: UInt8` and a struct gives `comptime k = 5`, `T.k` is a `UInt8` in
generic code, while `A.k` is the literal.
:::

```pins

MojoGrimoire.Comptime.heldMembers 10586652392261363386

MojoGrimoire.Comptime.asPromised 8523836425958668178
```
