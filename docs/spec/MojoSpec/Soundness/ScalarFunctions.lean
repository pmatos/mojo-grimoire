import VersoManual
import MojoGrimoire.Soundness.ScalarFunctions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Soundness for programs of scalar functions" =>

:::moduleDocs (fingerprint := "1914423686906890278")
:::

Soundness extends from a single main to programs with any number of parameterless functions over Int and Bool. The scalar grammar has no calls yet, so only `main` runs; every other function must still pass validation.

:::readable MojoGrimoire.Soundness.runScalarFunctions (fingerprint := "9429362161231986154")
Every valid source program of scalar functions, with its implicit operations made explicit once, finishes or reports an allowed error at every fuel and available stack depth. The run calls its `main`, and its execution includes the destruction of all remaining owned locals when main exits. No execution of such a program gets stuck or is rejected.
:::

:::readable MojoGrimoire.Soundness.soundScalarFunctions (fingerprint := "11198637395752956447")
The guarantee applies in particular at the default stack depth.
:::
