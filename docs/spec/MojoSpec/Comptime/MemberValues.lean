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

:::readable MojoGrimoire.Comptime.State.libraryName?
*Definition: the name of a type in an extension.* The type `Mutex[Int]` is one of `Mutex`, and an extension of `Mutex` is about it.
:::

:::readable MojoGrimoire.Comptime.State.givenTo MojoGrimoire.Comptime.boundsIn? MojoGrimoire.Comptime.givenMember?
*Rule: a member whose trait an extension gives.* Let a trait ask for a type `E`, let the struct `P` declare
`comptime E = Int`, and let only an extension of `P` list the trait. In a function with the parameter `X`, called with
`P` for `X`, the type `X.E` is then only what the trait says of it, some type with the bounds of `E`. An
`Int` is no value of it, and it can be printed only if a bound says so. `P.E` is `Int`, and so is `A.E` after `comptime A = P`.
When several traits in the bounds of `X` ask for `E`, the last of them by name decides: `X.E` is `Int` if `P` itself lists that one.
:::

```pins

MojoGrimoire.Comptime.heldMembers 10586652392261363386

MojoGrimoire.Comptime.asPromised 9159865648099612740

MojoGrimoire.Comptime.State.givenTo 17176315586305466736

MojoGrimoire.Comptime.givenMember? 12509383547774291764

MojoGrimoire.Comptime.boundsIn? 115243501995273100

MojoGrimoire.Comptime.State.libraryName? 6968175641240491889

```
