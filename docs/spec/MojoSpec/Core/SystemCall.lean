import VersoManual
import MojoGrimoire.Core.SystemCall
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls of the system: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.systemRegisters MojoGrimoire.Core.systemInputs?
*Rule: the registers of a call.* The constraints name the register `rax` for the
result, unless there is none, then one register for each argument, then `rcx`,
`r11` and the memory as what the call changes. The arguments may stand in any
order. A register stands for one argument, and one is the number of the call.
Any other constraints are outside this semantics.
:::

:::readable MojoGrimoire.Core.systemPrefix MojoGrimoire.Core.systemCallName MojoGrimoire.Core.callRegisters?
*Definition: the name of a call.* The registers of a call are its name, where a
C function has its own. No C function has such a name.
:::

```pins

MojoGrimoire.Core.systemRegisters 8301579756098973400

MojoGrimoire.Core.systemInputs? 6768944711786303700

MojoGrimoire.Core.systemPrefix 7394557413167646667

MojoGrimoire.Core.systemCallName 17537566810909089183

MojoGrimoire.Core.callRegisters? 15173652553657270294
```
