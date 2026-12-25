import VersoManual
import MojoGrimoire.Check.HashCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Signatures of the hash operations" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.hashCall MojoGrimoire.Check.hashBytes MojoGrimoire.Check.hashedTy? MojoGrimoire.Check.hashParams MojoGrimoire.Check.readingSig MojoGrimoire.Check.hashSig
*Definition: the operations on a hasher.* Three operations hash a value: one
gives the state in which a hasher starts, one gives the hash from the last state, and one takes
a number, a vector, a `Bool`, a `String` or a view of bytes into a hasher that it is passed
`mut`. No program can name them.
:::

:::readable MojoGrimoire.Check.hashFunSig
*Rule: `hash` of a value without a hash.* `hash` takes one argument, whose
type conforms to `Hashable`. An argument of another type is a
`typeMismatch`, and any other number of arguments an `arityMismatch`.
:::

```pins
MojoGrimoire.Check.hashCall 6965392086443055177

MojoGrimoire.Check.hashedTy? 16013501336250225757

MojoGrimoire.Check.hashParams 5161825196023820545

MojoGrimoire.Check.readingSig 5275745115118935376

MojoGrimoire.Check.hashSig 2149831129943266750

MojoGrimoire.Check.hashFunSig 6816491475783886135

MojoGrimoire.Check.hashBytes 4531119048270857121
```
