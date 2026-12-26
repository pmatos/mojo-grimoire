import VersoManual
import MojoGrimoire.Check.HashCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Signatures of the hash operations" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.hashCall MojoGrimoire.Check.hashNumber MojoGrimoire.Check.hashLanes MojoGrimoire.Check.rawHash MojoGrimoire.Check.hashFinish MojoGrimoire.Check.takeNumber MojoGrimoire.Check.takeLanes MojoGrimoire.Check.hashedTy MojoGrimoire.Check.takeBytes MojoGrimoire.Check.takeHash MojoGrimoire.Check.hashBytes MojoGrimoire.Check.hashedTy? MojoGrimoire.Check.hashParams MojoGrimoire.Check.readingSig MojoGrimoire.Check.hashSig
*Definition: the operations on a hasher.* Three operations hash a value: one
gives the state in which a hasher starts, one gives the hash from the last state, and one takes
a number, a vector, a `Bool`, a `String` or a view of bytes into a hasher that it is passed `mut`. No
program can name them. A fourth reads any hasher and gives its hash. The hasher may be
one of the program, which then has a hidden method for each type of number and of vector,
for bytes and for its hash.
:::

:::readable MojoGrimoire.Check.hashFunSig
*Rule: `hash` of a value without a hash.* `hash` takes one argument, whose
type conforms to `Hashable`. An argument of another type is a
`typeMismatch`, and any other number of arguments an `arityMismatch`.
:::

```pins
MojoGrimoire.Check.hashNumber 9371373150866909395

MojoGrimoire.Check.rawHash 7393880174054531210

MojoGrimoire.Check.hashFinish 52732791216724724

MojoGrimoire.Check.takeNumber 1031595941614394766

MojoGrimoire.Check.takeBytes 14659774340164446503

MojoGrimoire.Check.takeHash 722071095463817702

MojoGrimoire.Check.hashCall 12832655637992505053

MojoGrimoire.Check.hashedTy? 10941857270280069072

MojoGrimoire.Check.hashParams 4775231398245463084

MojoGrimoire.Check.readingSig 5275745115118935376

MojoGrimoire.Check.hashSig 16107090288667979757

MojoGrimoire.Check.hashFunSig 6816491475783886135

MojoGrimoire.Check.hashBytes 4531119048270857121

MojoGrimoire.Check.hashLanes 9914028281337488828

MojoGrimoire.Check.takeLanes 12513690766958691565

MojoGrimoire.Check.hashedTy 10185730171178270799
```
