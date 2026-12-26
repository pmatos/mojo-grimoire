import VersoManual
import MojoGrimoire.Parse.MemoryResults
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Results that a call gives in memory" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.genericResults MojoGrimoire.Parse.libraryInMemory MojoGrimoire.Parse.heldResults MojoGrimoire.Parse.parameterResult MojoGrimoire.Parse.methodInMemory
*Definition: calls that give a value in memory.* A call gives its result in memory
when the function may raise, when it returns a reference, and when its result is
declared of a type parameter, whatever type that is in the call. `abs(x)`,
`l.pop()` and `o.or_else(x)` are such calls, and `len(l)` is none.
:::

:::readable MojoGrimoire.Parse.TyEnv.resultInMemory MojoGrimoire.Parse.TyEnv.inMemory
*Definition: values in memory.* A place is in memory, moved or not, and so is a tuple.
A literal, a computed number and what a conditional gives are not, but for a conditional
between two places.
:::

```pins
MojoGrimoire.Parse.genericResults 6727527558642565324

MojoGrimoire.Parse.libraryInMemory 1454370099894182450

MojoGrimoire.Parse.heldResults 57730109377810481

MojoGrimoire.Parse.parameterResult 1988196819322246236

MojoGrimoire.Parse.methodInMemory 11607974909395745872

MojoGrimoire.Parse.TyEnv.resultInMemory 15702398911433720130

MojoGrimoire.Parse.TyEnv.inMemory 9684554154816013122
```
