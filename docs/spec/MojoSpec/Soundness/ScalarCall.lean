import VersoManual
import MojoGrimoire.Soundness.ScalarCall
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Executing a call statement" =>

:::moduleDocs (fingerprint := "11743254993310825597")
:::

A statement may call a function with no arguments. The call runs the body of the function with less fuel, and destroys the `None` it gives back.

:::readable MojoGrimoire.Soundness.evalArgs_nil MojoGrimoire.Soundness.loadArgs_nil MojoGrimoire.Soundness.dropAll_nil MojoGrimoire.Soundness.destroy_none (fingerprint := "8450704895837816061")
A call with no arguments evaluates and reads none, and destroys no places before or after it. Destroying `None` changes nothing.
:::

:::readable MojoGrimoire.Soundness.evalCall_none MojoGrimoire.Soundness.execCall (fingerprint := "4468734410209335950")
When every function is safe to call with less fuel, calling a function with no parameters and discarding what it gives back yields nothing, and extends the store. The statement keeps its variables.
:::

:::readable MojoGrimoire.Soundness.RunsStmt.call (fingerprint := "2744087183064265126")
A call statement therefore keeps the frame of the caller: each local variable still holds its cell, and that cell its contents.
:::
