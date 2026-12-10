import VersoManual
import MojoGrimoire.Soundness.RefPlaces
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The references that places locate" =>

:::moduleDocs
:::

Locating a place follows the reference of its variable, takes a step for each field, and for each index a step to an element or none, since the one element of an `Int` is the `Int` itself. Which index takes a step depends on the values in the store, so the reference of a place is known up to its indices and to that choice.

:::readable MojoGrimoire.Soundness.At
*Definition: a reference at a place.* A reference lies at a place, up to the values of the place's indices, when it starts from the reference that the place's variable is bound to and takes one step to each field. Each index takes one step to an element, or no step, as an index into an `Int`, which is its own one element, does at run time; the definition does not say which. `q^` is the place `q`.
:::

:::readable MojoGrimoire.Soundness.At.congr
What lies at a place depends only on the binding of that variable.
:::

:::readable MojoGrimoire.Soundness.At.rebase
When the variable of a place is bound to a reference that lies at another place, its origin, what lies at the place also lies at the place with its variable replaced by the origin.
:::

:::readable MojoGrimoire.Soundness.runBind_ok MojoGrimoire.Soundness.runNested_ok
Two steps that succeed in sequence each succeed, the second from the machine that the first leaves. A step that takes stack levels and succeeds gives what the step inside gives.
:::

:::readable MojoGrimoire.Soundness.placeRef_at
Every reference that locating a place gives lies at the place, at any fuel and from any machine, whatever its indices run.
:::

```pins
MojoGrimoire.Soundness.At 1418066704485317726

MojoGrimoire.Soundness.At.congr 6407853845253244995

MojoGrimoire.Soundness.At.rebase 15966930109093118249

MojoGrimoire.Soundness.runBind_ok 12113324722131919896

MojoGrimoire.Soundness.runNested_ok 10849549532064936338

MojoGrimoire.Soundness.placeRef_at 6288065800293790065
```
