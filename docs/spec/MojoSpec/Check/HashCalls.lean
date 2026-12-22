import VersoManual
import MojoGrimoire.Check.HashCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Signatures of the hash operations" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.hashCall MojoGrimoire.Check.hashedTy? MojoGrimoire.Check.hashParams MojoGrimoire.Check.readingSig MojoGrimoire.Check.hashSig
*Definition: the operations on a hasher.* Three operations hash a value: one
gives the state in which a hasher starts, one gives the hash from the last state, and one takes
a number, a `Bool` or a `String` into a hasher that it is passed `mut`. No
program can name them.
:::

:::readable MojoGrimoire.Check.hashFunSig
*Rule: `hash` of a value without a hash.* `hash` takes one argument, whose
type conforms to `Hashable`. An argument of another type is a
`typeMismatch`, and any other number of arguments an `arityMismatch`.
:::

```pins

MojoGrimoire.Check.hashCall 3911795493143942388

MojoGrimoire.Check.hashedTy? 703169978068811101

MojoGrimoire.Check.hashParams 4044925015067373876

MojoGrimoire.Check.readingSig 5958078870110572567

MojoGrimoire.Check.hashSig 9248274974346281734

MojoGrimoire.Check.hashFunSig 771306625112682553
```
