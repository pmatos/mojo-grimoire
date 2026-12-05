import VersoManual
import MojoGrimoire.Soundness.CallFrame
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls and the cells of the caller" =>

:::moduleDocs (fingerprint := "4349979882550780732")
:::

A function body starts with its parameters as its only variables, each in a cell of its own, so the only cells it may change are those of its parameters and the ones it allocates. The cells of its caller keep their contents across the call.

:::readable MojoGrimoire.Soundness.Extends MojoGrimoire.Soundness.Confined (fingerprint := "3273963452854364820")
One store extends another when it is at least as large and holds the same value in every cell of the other. A run from some variables to others is confined when the store only grows, every cell of the old store that none of the starting variables names keeps its contents, and every variable added along the way lives in a cell that the old store did not have.
:::

:::readable MojoGrimoire.Soundness.Extends.refl MojoGrimoire.Soundness.Extends.trans MojoGrimoire.Soundness.Extends.get (fingerprint := "18163546802711564710")
A store extends itself, and a store that extends an extension of another extends that other store. A cell holds the same value in every store that extends its own.
:::

:::readable MojoGrimoire.Soundness.Confined.refl MojoGrimoire.Soundness.Confined.ofExtends MojoGrimoire.Soundness.Confined.trans MojoGrimoire.Soundness.Confined.scope MojoGrimoire.Soundness.Confined.extends_below (fingerprint := "16642450171700411757")
A run that changes nothing is confined, and so is one that only extends the store. Two confined runs in a row are confined to the variables of the first, since the variables the first adds live in new cells. Leaving a scope forgets the variables it added. A run confined to variables whose cells all lie past the end of some store, from a store that extends it, leaves a store that extends it too.
:::

:::readable MojoGrimoire.Soundness.Confined.push MojoGrimoire.Soundness.Confined.set (fingerprint := "13403487920565692592")
Declaring a variable in a cell just past the end of the store is confined, and so is writing the cell of one of the variables.
:::

:::readable MojoGrimoire.Soundness.Returns MojoGrimoire.Soundness.ParamCells MojoGrimoire.Soundness.ParamCells.nil (fingerprint := "11787691699604404018")
A result is a value of a type when it is `None` for the type `None`, and a complete scalar for a scalar type. Variables bind the parameters of a function when there is one for each parameter, in order, under its name, at the root of a cell of its own that holds a scalar of the parameter's type, owned when the parameter is `var`; no two of them share a cell. No variables bind no parameters.
:::

:::readable MojoGrimoire.Soundness.SafeCalls MojoGrimoire.Soundness.SafeCalls.mono (fingerprint := "10907397704546026670")
Every function of a program is safe to call below some fuel when, at each smaller fuel, from any store and any variables that bind its parameters in that store, its body gives back a value of its result type, only grows the store and changes no cell of the store it starts from but those of the variables, or runs out of fuel or stack. Safety below some fuel gives safety below any smaller fuel.
:::
