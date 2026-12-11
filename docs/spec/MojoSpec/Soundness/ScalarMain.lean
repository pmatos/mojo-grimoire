import VersoManual
import MojoGrimoire.Soundness.ScalarMain
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Soundness for integer and Boolean programs" =>

:::moduleDocs
:::

Soundness for the first fragment covers programs that consist only of a parameterless main with local variables of type Int or Bool. For these programs it is the source form of the statement, restricted to source syntax. Such a program is one program of scalar functions, so the result is an instance of the soundness of that wider fragment.

:::readable MojoGrimoire.Soundness.runScalarMain
Every valid scalar source main, with its implicit operations made explicit once, finishes or reports an allowed error at every fuel and available stack depth. Execution includes the destruction of all remaining owned locals when main exits. No execution of such a program gets stuck or is rejected.
:::

:::readable MojoGrimoire.Soundness.soundScalarMain (pin := MojoGrimoire.Soundness.scalarStmt)
The guarantee applies in particular at the default stack depth. The fragment permits `pass`, initialized and blank local declarations, assignment, arithmetic, comparison, short-circuit logic, print, if, while, calls with scalar arguments, as statements and inside expressions, so a `main` may call itself, and `return`, which in `main` gives back nothing.
:::

```pins
MojoGrimoire.Soundness.runScalarMain 15399298442250195796

MojoGrimoire.Soundness.soundScalarMain 14632876175780509641

MojoGrimoire.Soundness.scalarStmt 18149971120526748495
```
