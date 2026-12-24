import VersoManual
import MojoGrimoire.Comptime.SystemCall
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calling the system by an instruction: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.knownText? MojoGrimoire.Comptime.systemCallBody?
*Rule: `inlined_assembly` for the system.* A call of `inlined_assembly` with the
text `syscall` hands its arguments to the system, and gives the number that comes
back as a value of the type that it names. For `NoneType` it gives nothing. A
call with `has_side_effect=False` may be left out by a compiler, so it is outside
this semantics.
:::

```pins

MojoGrimoire.Comptime.knownText? 9214218462975988111

MojoGrimoire.Comptime.systemCallBody? 12453834868149876421
```
