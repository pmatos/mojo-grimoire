import VersoManual
import MojoGrimoire.Interp.DynamicCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What open libraries do: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.inLibrary MojoGrimoire.Interp.symbolAddress MojoGrimoire.Interp.dataNames
*Rule: the address of a name.* A name of a library has one address in a run, whichever library finds it.
In the program itself, a function that the program exports comes before one of C with the same name.
A name that is not there has the address 0. The number `signgam` is 0 at first. What other data hold has no
meaning here.
:::

:::readable MojoGrimoire.Interp.dynamicResult
*Rule: the operations.* Opening gives the word of the library, or raises the error. The call of a name
that is not there ends the run with the reason `symbol not found`, and what C has not written yet of its
output is lost. Closing does nothing to a function that another handle or the program still has.
:::

:::readable MojoGrimoire.Interp.callLibrary MojoGrimoire.Interp.withFunctionResult
*Rule: a call by an address.* The function is found when the call runs. If it is one of C, the call is
that of `external_call`. An address where no function is has no meaning here. A C function may give a function: the program takes the one at the
address, and an address with none can be compared but not called. `dlsym` called as a C function gives
the address of a name.
:::

:::readable MojoGrimoire.Interp.callExported
*Rule: a call of an exported function by its address.* The arguments cross in registers as those of a call
of C do. The function takes from them what its own parameters say, and its result crosses back in the same
way. Where the two do not agree on what a register holds, the call has no meaning here.
:::

```pins
MojoGrimoire.Interp.inLibrary 16966869815793234520

MojoGrimoire.Interp.symbolAddress 16901053309326623498

MojoGrimoire.Interp.dataNames 2490952572594612424

MojoGrimoire.Interp.dynamicResult 5517446067184061888

MojoGrimoire.Interp.callLibrary 8646070269164730734

MojoGrimoire.Interp.withFunctionResult 8232166686858962639

MojoGrimoire.Interp.callExported 16609462639741056051
```
