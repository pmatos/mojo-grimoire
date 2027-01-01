import VersoManual
import MojoGrimoire.Parse.StoreTargets
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Values that no subscript is stored into" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.lacksStore MojoGrimoire.Parse.onlyStores MojoGrimoire.Parse.storesInValue
*Rule: assignment to a subscript of no place.* A struct with a setter alone has no place `s[i]`, and
`s[i] = v` is a `missingMethod`, also in `q[0][i] = v`, where a getter gives the struct. When the
struct has both methods and the getter of `q` gives a new value that no setter of `q` takes back,
`q[0][i] = v` would change a value that cannot change, which is an `immutablePlace`. A dictionary has no
setter when its keys or values cannot be destroyed, and the assignment is then a `violatedConstraint`, or an
`unprovenConstraint` for a type parameter.
:::

:::readable MojoGrimoire.Parse.storedIndices?
*Definition: indices that choose.* In `s[i] = v` and `s[i] += v` the index is bound as several indices are when
the struct has no setter, its getters give values, and there are several of them or one that may take more
indices. The getter that the index chooses is called, and nothing stores the value.
:::

:::readable MojoGrimoire.Parse.listMisfits MojoGrimoire.Parse.listMisfit
*Rule: a list of structs as an index.* A getter whose index is a list of numbers, truth values or
texts does not take a list literal with a struct of the program in it. That error comes before
those of the assigned value, of an operator and of a call that gets the element.
:::

:::readable MojoGrimoire.Parse.misread?
*Rule: a store asks for the getter first.* `s[i] = v` calls the setter alone, but one of the getters that the body sees must take
the index too. When none does, that is the error of the call of the getter, `noMatchingMethod` for several, and when
two fit equally well it is an `ambiguousCall`. These errors come before those of the setter.
:::

```pins
MojoGrimoire.Parse.storedIndices? 9100982674722735582

MojoGrimoire.Parse.lacksStore 6486501799260981201

MojoGrimoire.Parse.onlyStores 17242909298399915641

MojoGrimoire.Parse.storesInValue 14468420169259116683

MojoGrimoire.Parse.listMisfits 2082286544075739417

MojoGrimoire.Parse.listMisfit 13971756609526249763

MojoGrimoire.Parse.misread? 3746475064314540389

```
