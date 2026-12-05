import VersoManual
import MojoGrimoire.Soundness.ScalarFunctions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Soundness for programs of scalar functions" =>

:::moduleDocs (fingerprint := "3797399082965179302")
:::

Soundness extends from a single main to programs with any number of parameterless functions over Int and Bool, which may call each other, recursively too, and may return an Int or a Bool. Every function must pass validation.

:::readable MojoGrimoire.Soundness.scalarBodyRuns (fingerprint := "7144646126668630274")
The body of every function of a valid program of scalar functions, run from no variables, is safe at some fuel when every function is safe to call with less fuel. It gives back a value of the function's result type, and keeps every cell of its caller: its own locals live in new cells, and its final cleanup, or the cleanup of a `return`, destroys only those. A body whose end is reachable belongs to a function that returns `None`, since a valid program has no missing return, and reaching the end gives back `None`.
:::

:::readable MojoGrimoire.Soundness.scalarSafeCalls (fingerprint := "3458836349923332510")
By induction on fuel, every function of such a program is safe to call at every fuel. There is no fuel below zero, and the body of a function run at some fuel calls functions only with less.
:::

:::readable MojoGrimoire.Soundness.runScalarFunctions (fingerprint := "9429362161231986154")
Every valid source program of scalar functions, with its implicit operations made explicit once, finishes or reports an allowed error at every fuel and available stack depth. The run calls its `main`, which is safe like every other function. A call that never returns, such as a function that calls itself, runs out of fuel or stack. No execution of such a program gets stuck or is rejected.
:::

:::readable MojoGrimoire.Soundness.soundScalarFunctions (fingerprint := "11198637395752956447")
The guarantee applies in particular at the default stack depth.
:::
