import VersoManual
import MojoGrimoire.Soundness.ScalarCall
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Executing a call statement" =>

:::moduleDocs (fingerprint := "4909269209374042945")
:::

A statement may call a function with no arguments. The call runs the body of the function with less fuel, and destroys the value it gives back, `None`, an integer or a Boolean.

:::readable MojoGrimoire.Soundness.evalArgs_nil MojoGrimoire.Soundness.loadArgs_nil MojoGrimoire.Soundness.destroy_none MojoGrimoire.Soundness.destroy_returned (fingerprint := "10078061790722711572")
A call with no arguments evaluates and reads none, and destroys no places before or after it. Destroying `None`, or any value that a function of the fragment gives back, changes nothing.
:::

:::readable MojoGrimoire.Soundness.evalCall_discard MojoGrimoire.Soundness.execCall (fingerprint := "7203857213439549878")
When every function is safe to call with less fuel, calling a function with no parameters and discarding what it gives back yields nothing, and extends the store. The statement keeps its variables.
:::

:::readable MojoGrimoire.Soundness.RunsStmt.call (fingerprint := "3663006984893525647")
A call statement therefore keeps the frame of the caller: each local variable still holds its cell, and that cell its contents.
:::
