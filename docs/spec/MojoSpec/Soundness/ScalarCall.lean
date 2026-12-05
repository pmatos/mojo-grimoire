import VersoManual
import MojoGrimoire.Soundness.ScalarCall
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Executing a call statement" =>

:::moduleDocs (fingerprint := "8211470524026234864")
:::

A statement may call a function with no arguments. The call runs the body of the function with less fuel, and destroys the value it gives back, `None`, an integer or a Boolean.

:::readable MojoGrimoire.Soundness.execCall (fingerprint := "10032945234835623649")
When every function is safe to call with less fuel, a statement that calls a function with no parameters, and discards what it gives back, extends the store and keeps its variables.
:::

:::readable MojoGrimoire.Soundness.RunsStmt.call (fingerprint := "3256595896648862862")
A call statement therefore keeps the frame of the caller: each local variable still holds its cell, and that cell its contents.
:::
