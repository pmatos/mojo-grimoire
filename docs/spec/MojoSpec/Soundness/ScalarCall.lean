import VersoManual
import MojoGrimoire.Soundness.ScalarCall
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Executing a call statement" =>

:::moduleDocs (fingerprint := "17455445011778770483")
:::

A statement may call a function with scalar arguments. The call evaluates its arguments, runs the body of the function with less fuel from its parameters, and destroys the value it gives back, `None`, an integer or a Boolean.

:::readable MojoGrimoire.Soundness.execCall (fingerprint := "3387168040871293550")
When every function is safe to call with less fuel and the store agrees with the frame of the variables, a statement that calls a function with scalar parameters, with arguments that run at their parameters' types, and discards what it gives back, extends the store and keeps its variables.
:::

:::readable MojoGrimoire.Soundness.RunsStmt.call (fingerprint := "4230956771952005606")
A call statement whose call has a type therefore keeps the frame of the caller: each local variable still holds its cell, and that cell its contents.
:::
