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
Each assignment targets a declared receiver field or a mutable scalar parameter. Both arms of an `if` inherit any guarantee that the receiver is empty. After a branch or inside a loop, this rule makes no such assumption. This rule covers a bare `return` at the end of a block. A conditional with two returning arms must also end its block. These blocks contain no `break` or `continue`.
:::

:::readable MojoGrimoire.Soundness.ReceiverFrame.complete MojoGrimoire.Soundness.InitializerPost.cleanup
Both fallthrough and a bare return require an exit with no uninitialized part of `self`. Cleanup ends the owned parameters and leaves the completed receiver intact.
:::

:::readable MojoGrimoire.Soundness.InitializerWrites.valid MojoGrimoire.Soundness.InitializerWrites.run
A nested block can leave some receiver paths pending. Every assignment preserves the types of the parameter cells. Values in scalar cells may change, and new cells can be allocated. Whether a block returns or reaches the end of the initializer, successful execution leaves no receiver path pending.
:::

:::readable MojoGrimoire.Soundness.safeInitializerWrites MojoGrimoire.Soundness.safeSourceInitializerWrites
In an accepted program without destructors, take an explicit initializer with `out self` followed by scalar or borrowed struct parameters and a body of these assignments, branches, loops and returns. To apply the initializer body rule, assume that if the program is in the shared fragment, its functions can run safely at smaller fuel. For a source program, validation supplies this fact. Cleanup of owned parameters leaves the completed receiver intact, and every borrowed parameter still holds a whole value of its type.
:::

:::readable MojoGrimoire.Soundness.evalInitializerWrites
Consider a construction used as a value, with no inserted drops at the call. Assume a valid caller frame, suitable arguments and safe calls at smaller fuel. The initializer above completes the receiver before the first read. Cleanup of argument temporaries preserves it for the second read. A successful construction supplies a whole struct, and among the caller’s original cells only scalar variables may change.
:::

```pins
MojoGrimoire.Soundness.InitializerWrites 10823244760704293195

MojoGrimoire.Soundness.InitializerWrites.plain 13685856572955965264

MojoGrimoire.Soundness.InitializerWrites.run 13788725871036218599

MojoGrimoire.Soundness.safeInitializerWrites 9556095101628097341

MojoGrimoire.Soundness.evalInitializerWrites 6201462650053070802

MojoGrimoire.Soundness.safeSourceInitializerWrites 1776427243454802369

MojoGrimoire.Soundness.InitializerWrites.valid 9690757651344511031

MojoGrimoire.Soundness.ReceiverFrame.complete 9743773727781426770

MojoGrimoire.Soundness.InitializerPost.cleanup 10568553592053158530
```
