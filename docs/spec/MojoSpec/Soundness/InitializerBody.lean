import VersoManual
import MojoGrimoire.Soundness.InitializerBody
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Completing a receiver by field assignments" =>

:::moduleDocs
:::

An initializer may write fields and mutable scalar parameters inside branches and loops. Which fields can be read depends on which assignments precede the read on every path.

:::readable MojoGrimoire.Soundness.InitializerWrites MojoGrimoire.Soundness.InitializerWrites.plain
Each assignment targets a declared receiver field or a mutable scalar parameter. Both arms of an `if` inherit any guarantee that the receiver is empty. After a branch or inside a loop, this rule makes no such assumption. These blocks have no return or explicit loop exit.
:::

:::readable MojoGrimoire.Soundness.InitializerWrites.valid MojoGrimoire.Soundness.InitializerWrites.run
A nested block can leave some receiver paths pending. Every assignment preserves the types of the parameter cells. Values in scalar cells may change, and new cells can be allocated. At the end of the initializer, validation requires that no part of the receiver remain uninitialized. Successful execution then leaves no receiver path pending.
:::

:::readable MojoGrimoire.Soundness.safeInitializerWrites MojoGrimoire.Soundness.safeSourceInitializerWrites
In an accepted program without destructors, take an explicit initializer with `out self` followed by scalar or borrowed struct parameters and a body of these assignments, branches and loops. To apply the initializer body rule, assume that if the program is in the shared fragment, its functions can run safely at smaller fuel. For a source program, validation supplies this fact. Cleanup of owned parameters leaves the completed receiver intact, and every borrowed parameter still holds a whole value of its type.
:::

:::readable MojoGrimoire.Soundness.evalInitializerWrites
Consider a construction used as a value, with no inserted drops at the call. Assume a valid caller frame, suitable arguments and safe calls at smaller fuel. The initializer above completes the receiver before the first read. Cleanup of argument temporaries preserves it for the second read. A successful construction supplies a whole struct, and among the caller’s original cells only scalar variables may change.
:::

```pins
MojoGrimoire.Soundness.InitializerWrites 8497030604151302409

MojoGrimoire.Soundness.InitializerWrites.plain 13685856572955965264

MojoGrimoire.Soundness.InitializerWrites.run 5348052558511120957

MojoGrimoire.Soundness.safeInitializerWrites 9556095101628097341

MojoGrimoire.Soundness.evalInitializerWrites 6201462650053070802

MojoGrimoire.Soundness.safeSourceInitializerWrites 1776427243454802369

MojoGrimoire.Soundness.InitializerWrites.valid 17803025722271120275
```
