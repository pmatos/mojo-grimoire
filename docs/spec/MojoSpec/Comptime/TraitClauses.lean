import VersoManual
import MojoGrimoire.Comptime.TraitClauses
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Signatures that a trait cannot have: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.clausedMethods
*Rule: no `where` in a trait.* A method of a trait with a `where` is `invalidParameter`, whatever the claim
asks, and also when it has a body. The error comes after those of all bodies.
:::

:::readable MojoGrimoire.Comptime.openResults
*Rule: a reference into a value of an open type.* A function that returns `ref[x] T` for a parameter
`x: T` or `mut x: T`, where `T` is a type parameter, or `Self` in a trait, is `escapingReference`: a
register-passable type would have no memory there. With `ref x: T` it is a reference like any
other. This error comes after those of all bodies, too.
:::

```pins

MojoGrimoire.Comptime.clausedMethods 6350664930973903589

MojoGrimoire.Comptime.openResults 13382475333797775629
```
