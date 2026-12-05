import VersoManual
import MojoGrimoire.Soundness.CallFrame
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls and the cells of the caller" =>

:::moduleDocs (fingerprint := "2694520024969736552")
:::

A function body starts with no variables, so the only cells it may change are the ones it allocates. The cells of its caller keep their contents across the call.

:::readable MojoGrimoire.Soundness.Extends MojoGrimoire.Soundness.Confined (fingerprint := "3273963452854364820")
One store extends another when it is at least as large and holds the same value in every cell of the other. A run from some variables to others is confined when the store only grows, every cell of the old store that none of the starting variables names keeps its contents, and every variable added along the way lives in a cell that the old store did not have.
:::

:::readable MojoGrimoire.Soundness.Extends.refl MojoGrimoire.Soundness.Extends.trans MojoGrimoire.Soundness.Extends.get (fingerprint := "18163546802711564710")
A store extends itself, and a store that extends an extension of another extends that other store. A cell holds the same value in every store that extends its own.
:::

:::readable MojoGrimoire.Soundness.Confined.refl MojoGrimoire.Soundness.Confined.ofExtends MojoGrimoire.Soundness.Confined.trans MojoGrimoire.Soundness.Confined.scope MojoGrimoire.Soundness.Confined.extends_nil (fingerprint := "18435155520383224937")
A run that changes nothing is confined, and so is one that only extends the store. Two confined runs in a row are confined to the variables of the first, since the variables the first adds live in new cells. Leaving a scope forgets the variables it added. A run from no variables at all extends the store it started from.
:::

:::readable MojoGrimoire.Soundness.Confined.push MojoGrimoire.Soundness.Confined.set (fingerprint := "13403487920565692592")
Declaring a variable in a cell just past the end of the store is confined, and so is writing the cell of one of the variables.
:::

:::readable MojoGrimoire.Soundness.Returns MojoGrimoire.Soundness.SafeCalls MojoGrimoire.Soundness.SafeCalls.mono (fingerprint := "9170961601117666983")
Every function of a program is safe to call below some fuel when, at each smaller fuel and from any store, its body run from no variables gives back a value of its result type, `None` for the type `None` and a complete scalar for a scalar type, and extends the store, or runs out of fuel or stack. Safety below some fuel gives safety below any smaller fuel.
:::
