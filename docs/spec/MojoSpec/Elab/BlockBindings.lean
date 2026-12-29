import VersoManual
import MojoGrimoire.Elab.BlockBindings
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Extending a lexical scope" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.TyEnv MojoGrimoire.Elab.Slots.typeAt MojoGrimoire.Elab.Slots.typeAt_eq MojoGrimoire.Elab.Slots.indexed MojoGrimoire.Elab.Slots.indexed_eq MojoGrimoire.Elab.refreshed MojoGrimoire.Elab.refreshed_eq
*Theorem.* The type of a variable comes from its nearest declaration.
Keeping the first answer for each name on entry to a block or after
a statement preserves both the slots and the ordered types in scope.
:::

:::readable MojoGrimoire.Elab.refTarget MojoGrimoire.Elab.heldSlots MojoGrimoire.Elab.Slots.past (pin := MojoGrimoire.Elab.directTarget) (pin := MojoGrimoire.Check.iteratorArray)
A reference bound to a variable or a path of fields has that place
as its direct target even with a final `^`. If the root is an alias,
its own direct target replaces it. An alias without a direct target
leaves the reference without one. Arrays of borrowed list iterators
keep their source lists alive. A pointer keeps its possible targets
alive. After each statement the scope records which variables may
lack a value and which hold a pointer to any origin.
:::

```pins
MojoGrimoire.Elab.TyEnv 16700108291627664362

MojoGrimoire.Elab.refTarget 5306944935354179029

MojoGrimoire.Elab.heldSlots 4167505036860902023

MojoGrimoire.Elab.Slots.past 16302647016275492937

MojoGrimoire.Elab.directTarget 28848439169078167

MojoGrimoire.Check.iteratorArray 17575490714977334107

MojoGrimoire.Elab.Slots.typeAt 11252658087829074329

MojoGrimoire.Elab.Slots.typeAt_eq 17849673828740665712

MojoGrimoire.Elab.Slots.indexed 8651889526349564281

MojoGrimoire.Elab.Slots.indexed_eq 14722020386761376725

MojoGrimoire.Elab.refreshed 3297792809661196945

MojoGrimoire.Elab.refreshed_eq 2342133444365619370
```
